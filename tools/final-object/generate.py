"""Reproduce the trusted, finite final-object elaboration proposal.

The two research helpers are external inputs, pinned to the published code
blocks on Hub #707 and #703. Use only those exact reviewed scripts.
"""
import argparse
from hashlib import sha256
import importlib.util
import json
from pathlib import Path

ROOT = "is-final-constant-is-final"
SHAPE = "Δ¹"


def load_helper(folder, name, checksum):
    path = folder / f"{name}.py"
    if sha256(path.read_bytes()).hexdigest() != checksum:
        raise ValueError(f"unexpected research helper: {path}")
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


class History(dict):
    """Record actual lookups, including unfolding through earlier definitions."""

    def __init__(self, replay):
        super().__init__()
        self.replay = replay
        self.calls = set()
        self.support = {}

    def __getitem__(self, name):
        self.calls.add(name)
        return super().__getitem__(name)

    def __setitem__(self, name, pair):
        self.support[name] = sorted(self.calls)
        self.calls.clear()
        # A cached reduction from a different declaration can hide a lookup.
        for fn in (self.replay.wh, self.replay.same, self.replay.principal):
            fn.cache_clear()
        super().__setitem__(name, pair)


def lower(node, earlier, terms=(), cubes=()):
    """Free term slots stand for the ordered prefix until Lean instantiates them."""
    k, args = node.k, node.a

    def go(term):
        return lower(term, earlier, terms, cubes)

    if k == "ref":
        return {"var": len(terms) + earlier.index(args[0])}
    if k == "v":
        return {"var": terms.index(node)}
    if k == "c":
        return {"var": cubes.index(node)}
    if k in ("0", "1", "T"):
        return {"0": "zero", "1": "one", "T": "top"}[k]
    if k == "U":
        level = {"var": 0}
        for _ in range(args[0]):
            level = {"succ": level}
        return {"univ": level}
    if k in ("pi", "sg", "lam"):
        x, domain, body = args
        tag = "sigma" if k == "sg" else k
        return {tag: [go(domain), lower(body, earlier, (x, *terms), cubes)]}
    if k in ("sl", "sp"):
        x, guard, body = args
        if x.k != "c":
            raise ValueError("expected an interval point")
        tag = "shapeLam" if k == "sl" else "shapePi"
        return {tag: ["interval", lower(guard, earlier, terms, (x, *cubes)),
                      lower(body, earlier, terms, (x, *cubes))]}
    if k == "J":
        carrier, start, motive, method, end, path = args
        # The kernel binds the endpoint and then the path in its motive.
        m = lower(motive, earlier, (None, None, *terms), cubes)
        applied = {"app": [{"app": [m, {"var": 1}]}, {"var": 0}]}
        return {"idElim": [go(carrier), go(start), applied, go(method), go(end), go(path)]}
    if k == "res":
        base, left, right = args
        p, a = map(go, left.a)
        q, b = map(go, right.a)
        return {"restrict": [go(base), {"disj": [p, q]}, {"recOr": [p, a, q, b]}]}
    if k == "bd":
        value, restriction = args
        if restriction.k != "res":
            raise ValueError("missing restriction")
        witness = {"lam": [go(restriction), {"var": 0}]}
        return {"coerce": [witness, go(restriction[0]), go(value)]}
    if k in ("first", "second", "refl"):
        return {{"first": "fst", "second": "snd", "refl": "refl"}[k]: go(args[0])}
    if k in ("app", "sa", "pair", "id", "ceq"):
        return {{"sa": "shapeApp", "ceq": "eq"}.get(k, k): list(map(go, args))}
    raise ValueError(f"unsupported in the pinned closure: {k}")


def generate(folder, capture, dependencies, levels):
    if not __debug__:
        raise ValueError("research assertions must be enabled")
    source = load_helper(folder, "verify_final_object",
                         "3e4f2d829fdf144fe3e5fcb9983a15e0f39faa4988dcd4441ca5c2b611fc9ce6")
    replay = load_helper(folder, "verify_bridge",
                         "6dcebd17acde014715352e13a717f24c940a64ed7aab05977b7ffa3a635929ad")
    _, slots, links = replay.prep(replay.input_text("f"))
    history = History(replay)
    replay.glob = history
    replay.run("f")

    # Reconcile the lexical candidates, never infer proof support from them.
    decls = dependencies["formalizations"]["declarations"]
    root = next(d for d in decls if d["name"] == ROOT)
    guesses = {decls[e["target"]]["name"] for e in root["direct_edges"]}
    if guesses != set(links[ROOT]) or root["holes"]:
        raise ValueError("unexpected dependency report for root")
    skipped = levels["formalizations"]["skipped"]
    if not any(x["id"] == root["id"] and x["reason"] == "outside_supported_source_templates"
               for x in skipped):
        raise ValueError("reconcile the changed universe audit before regenerating")
    if capture["manifest"]["revision"] != source.ROOT_SHA:
        raise ValueError("different project")
    origins = {}
    for path, rows in source.MANIFEST:
        pin = source.ROOT_SHA if path.startswith("src/categories/") else source.UPSTREAM_SHA
        module, = [m for m in capture["modules"] if m["key"]["path"] == path
                   and m["key"]["revision"] == pin]
        for line, name in rows.items():
            event, = [e for e in module["events"] if e["line"] == line]
            if event["tag"] == "parameter":
                if not set(name.split()) <= set(event["names"]):
                    raise ValueError("parameter mismatch")
                continue
            if event["tag"] != "definition" or event["names"] != [name]:
                raise ValueError("declaration mismatch")
            origins[name] = dict(file=module["key"], command=event)

    entries, earlier = [], []
    for name, (header, body) in history.items():
        if name not in origins:
            raise ValueError("unexpected definition before the root")
        entry = dict(origin=origins[name], generalized=slots[name],
                     signature=lower(header, earlier), term=lower(body, earlier),
                     references=[n for n in links[name] if n != SHAPE],
                     consultations=history.support[name], usesInterval=SHAPE in links[name])
        entries.append(entry)
        earlier.insert(0, name)
        if name == ROOT:
            break
    if len(entries) != 37 or set(earlier) | {SHAPE} != set(origins) or earlier[0] != ROOT:
        raise ValueError("incomplete closure")
    return dict(manifest=capture["manifest"], interval=origins[SHAPE], entries=entries)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for arg in ("helpers", "capture", "dependencies", "levels", "output"):
        cli.add_argument(arg, type=Path)
    args = cli.parse_args()
    plan = generate(args.helpers, *(json.loads(path.read_bytes())
                    for path in (args.capture, args.dependencies, args.levels)))
    args.output.write_text(json.dumps(plan, ensure_ascii=False, separators=(",", ":")) + "\n",
                           encoding="utf-8")
