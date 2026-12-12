#!/usr/bin/env python3
"""Untrusted proof search for the closed, fully instantiated BR-1 request.

Only back references and ordinary data are emitted. The verifier independently
reconstructs the derivation at each row and checks all source judgments.
Run once per process on the fixed input. Search is partial. An exception
does not establish a negative Rzk judgment. No proof by search is trusted.
"""
import argparse
import json
from functools import cache
from typing import NamedTuple


class Term(tuple):
    """Hash-consed syntax. Children are canonical Term objects or numbers."""
    __slots__ = ()
    __hash__ = object.__hash__
    __eq__ = object.__eq__
    __ne__ = object.__ne__

    def __repr__(self):
        return pretty(self, 4)


@cache
def term(tag, *args):
    return Term((tag, *args))


def pretty(e, depth=3):
    if isinstance(e, int):
        return str(e)
    if e in names:
        return names[e]
    if e[0] in ("var", "cv", "univ"):
        return {"var": "#", "cv": "t", "univ": "U"}[e[0]] + str(e[1])
    if not depth:
        return e[0] + "…"
    return e[0] + ("(" + ", ".join(pretty(x, depth - 1) for x in e[1:]) + ")" if len(e) > 1 else "")


names = {}
V = lambda n: term("var", n)
U = lambda n: term("univ", n)
C = lambda n: term("cv", n)
app = lambda f, x: term("app", f, x)
at = lambda f, p: term("shapeApp", f, p)
z = term("zero")
o = term("one")
top = term("top")
binders = {"lam", "pi", "sigma"}
shapes = {"shapePi", "shapeLam"}
stable = {"app", "pi", "sigma", "id", "shapePi", "restrict", "unitType"}


def read(e, cube=False):
    if isinstance(e, str):
        assert e in {"top", "zero", "one"}
        return term(e)
    (k, a), = e.items()
    if k == "var":
        return C(a) if cube else V(a)
    if k == "univ":
        n = 0
        while "succ" in a:
            n += 1
            a = a["succ"]
        assert a == {"var": 0}
        return U(n)
    if k in shapes:
        assert a[0] == "interval"
        a = a[1:]
    args = a if isinstance(a, list) else [a]
    return term(k, *(read(x, k == "eq" or (k == "shapeApp" and i == 1))
                     for i, x in enumerate(args)))


def binds(k, i):
    return int(k in binders and i == 1) + 2 * int(k == "idElim" and i == 2)


@cache
def shift(e, n=1, c=0, d=0, u=0):
    k = e[0]
    if k == "var":
        return V(e[1]+n) if e[1] >= d else e
    if k == "cv":
        return C(e[1]+c) if e[1] >= u else e
    if k == "univ" or (n == 0 and c == 0):
        return e
    return term(k, *(shift(x, n, c, d+binds(k, i), u+(k in shapes))
                     for i, x in enumerate(e[1:])))


@cache
def inst(e, args=(), cube=None, d=0, u=0):
    """Simultaneous substitution below d term and u cube binders."""
    k = e[0]
    if k == "var":
        i = e[1]-d
        if i < 0:
            return e
        if i < len(args):
            return shift(args[i], d, u)
        return V(e[1]-len(args))
    if k == "cv":
        if cube is None or e[1] < u:
            return e
        if e[1] == u:
            return shift(cube, 0, u)
        return C(e[1]-1)
    if k == "univ":
        return e
    return term(k, *(inst(x, args, cube, d+binds(k, i), u+(k in shapes))
                     for i, x in enumerate(e[1:])))


def sub(e, a):
    return inst(e, (a,))


def point(e, p):
    return inst(e, (), p)


def forget(r, x):
    assert r[0] == "restrict"
    return term("coerce", term("lam", r, V(0)), r[1], x)


class Context(NamedTuple):
    cubes: int = 0
    faces: tuple = ()
    types: tuple = ()

    def ext(self, a):
        return self._replace(types=(a, *self.types))

    def face(self, p):
        return self._replace(faces=(p, *self.faces))

    def shape(self, p):
        return Context(self.cubes+1, (p, *(shift(t, 0, 1) for t in self.faces)),
                       tuple(shift(t, 0, 1) for t in self.types))


empty = Context()


rows = []
closed = {}
roots = []
types = {}
proven = {}


def emit(g, goal, op, args, *children):
    """Memoize the first proof found for the exact context and judgment."""
    assert all(isinstance(k, int) and 0 <= k < len(rows) for k in children)
    key = (g, *goal)
    if key not in proven:
        proven[key] = len(rows)
        rows.append((op, g, args, children))
        if goal[0] == "has":
            prev = types.setdefault((g, goal[1]), goal[2])
            if prev[0] == "restrict" and prev[1] is goal[2]:
                types[g, goal[1]] = goal[2]
    return proven[key]


def has(g, e, a, op, args, *children):
    return emit(g, ("has", e, a), op, args, *children)


def te(g, x, y, a, op, args, *children):
    return emit(g, ("termEq", x, y, a), op, args, *children)


def ty(g, a, b, n, op, args, *children):
    return emit(g, ("typeEq", a, b, n), op, args, *children)


def form(g, a, n=None):
    i = level(g, a)
    if n is None or n == i:
        return proven[g, "form", a, i]
    if n < i:
        raise ValueError("classifier", a, n, i)
    return emit(g, ("form", a, n), "raise", [a, i, n], form(g, a))


@cache
def context(g):
    # The telescope of this input is well formed without the local faces.
    if g.faces:
        return emit(g, ("context",), "faces", [], context(g._replace(faces=())))
    if not g.types:
        return emit(g, ("context",), "base", [])
    p = g._replace(types=g.types[1:])
    a = g.types[0]
    return emit(g, ("context",), "extend", [a, level(p, a)], context(p), form(p, a))


@cache
def local(e):
    if e[0] == "recOr":
        return True
    if e[0] == "restrict":
        return local(e[1])
    return any(local(x) for x in e[1:] if isinstance(x, Term))


@cache
def level(g, e):
    def save(n, op, args, *children):
        emit(g, ("form", e, n), op, args, *children)
        return n
    if g.faces and not local(e):
        base = g._replace(faces=())
        n = level(base, e)
        return save(n, "faceType", [e, n], form(base, e))
    k, *s = e
    if k == "univ":
        return save(s[0]+1, "universe", s, context(g))
    if k in ("pi", "sigma"):
        a, b = s
        q = g.ext(a)
        i, j = level(g, a), level(q, b)
        return save(max(i, j), k, [a, b, i, j], form(g, a), form(q, b))
    if k == "id":
        a, x, y = s
        i = level(g, a)
        return save(i, k, [a, x, y, i], form(g, a), check(g, x, a), check(g, y, a))
    if k == "shapePi":
        gate, a = s
        q = g.shape(gate)
        i = level(q, a)
        return save(i, k, [gate, a, i], context(g), form(q, a))
    if k == "restrict":
        a, p, x = s
        i = level(g, a)
        return save(i, k, [a, p, x, i], form(g, a), check(g.face(p), x, a))
    a = infer(g, e)
    if a[0] != "univ":
        raise ValueError("type expected", e, a)
    return save(a[1], "decode", [e, a[1]], check(g, e, a))


@cache
def wh(e):
    if e[0] == "app":
        f = wh(e[1])
        if f[0] == "lam":
            return wh(sub(f[2], e[2]))
    if e[0] in ("fst", "snd"):
        p = wh(e[1])
        if p[0] == "pair":
            return wh(p[1 if e[0] == "fst" else 2])
    if e[0] == "shapeApp":
        f = wh(e[1])
        if f[0] == "shapeLam":
            return wh(point(f[2], e[2]))
    return e


class NeedType(ValueError):
    pass


def function_type(g, f, expected):
    try:
        return wh(infer(g, f))
    except NeedType:
        if f[0] != "lam":
            raise
        p = term("pi", f[1], shift(expected))
        check(g, f, p)
        return p


def infer(g, e):
    if e in closed:
        a, p = closed[e]
        if g != empty:
            has(g, e, a, "closed", [e, a], context(g), p)
        return a
    if (g, e) in types:
        return types[g, e]
    k, *s = e

    def save(a, args, *children):
        has(g, e, a, k, args, *children)
        return a

    if k == "var":
        i, = s
        a = g.types[i]
        return save(shift(a, i+1), [i, a], context(g))
    if k in ("pi", "sigma", "shapePi", "restrict", "id", "univ"):
        a = U(level(g, e))
        has(g, e, a, "encode", [e, a[1]], form(g, e))
        return a
    if k == "lam":
        a, body = s
        b = infer(g.ext(a), body)
        ty = term("pi", a, b)
        check(g, e, ty)
        return ty
    if k == "app":
        f, x = s
        p = wh(infer(g, f))
        if p[0] != "pi":
            raise ValueError("function", f, p)
        _, a, b = p
        return save(sub(b, x), [a, b, f, x], check(g, f, p), check(g, x, a))
    if k in ("fst", "snd"):
        x, = s
        p = wh(infer(g, x))
        assert p[0] == "sigma", (x, p)
        _, a, b = p
        result = a if k == "fst" else sub(b, term("fst", x))
        return save(result, [a, b, x], check(g, x, p))
    if k == "shapeApp":
        f, x = s
        p = wh(infer(g, f))
        assert p[0] == "shapePi" and p[1] == top, (e, p)
        return save(point(p[2], x), [p[2], f, x], check(g, f, p))
    if k == "coerce":
        c, a, x = s
        r = c[1]
        assert r[0] == "restrict" and e is forget(r, x)
        i = level(g, a)
        return save(a, [*r[1:], x, i], form(g, a), form(g, r), check(g, x, r))
    if k == "idElim":
        a, x, b, u, y, p = s
        h = g.ext(a)
        j = term("id", shift(a), shift(x), V(0))
        q = h.ext(j)
        return save(inst(b, (p, y)), [*s, level(g, a), level(q, b)],
                    form(g, a), check(g, x, a), form(h, j), form(q, b),
                    check(g, u, inst(b, (term("refl", x), x))),
                    check(g, y, a), check(g, p, term("id", a, x, y)))
    if k == "shapeLam":
        for (other, old), a in reversed(types.items()):
            if old[0] != k:
                continue
            n, c = len(g.types)-len(other.types), g.cubes-other.cubes
            if min(n, c) >= 0 and shift(old, n, c) is e:
                candidate = shift(a, n, c)
                check(g, e, candidate)
                return candidate
    raise NeedType("cannot infer", e)


def move(g, e, a, b):
    p = proven[g, "has", e, a]
    if a is b:
        return p
    if a[0] == b[0] == "univ" and a[1] <= b[1]:
        return has(g, e, b, "memberLift", [e, a[1], b[1]], p)
    if b[0] not in stable:
        raise ValueError("unstable transport", e, a, b)
    n = max(level(g, a), level(g, b))
    return has(g, e, b, "transport", [e, a, b, n], p, eqty(g, a, b, n))


@cache
def check(g, e, a):
    """Check introductions against the expected head before invariant transport."""
    if (g, "has", e, a) in proven:
        return proven[g, "has", e, a]
    k = e[0]
    if g.faces and not local(e) and not local(a):
        base = g._replace(faces=())
        return has(g, e, a, "faceTerm", [e, a], check(base, e, a))
    if e in closed:
        return move(g, e, infer(g, e), a)
    if k in ("lam", "pair", "refl", "shapeLam") and wh(a) is not a:
        h = wh(a)
        check(g, e, h)
        return move(g, e, h, a)

    def save(args, *children):
        return has(g, e, a, k, args, *children)

    if a[0] == "restrict" and k in ("lam", "app", "shapeApp", "var"):
        if k != "lam":
            t = infer(g, e)
            if wh(t)[0] == "restrict":
                return move(g, e, t, a)
        _, b, phi, y = a
        return has(g, e, a, "restrictIntro", [b, phi, y, e, level(g, a)],
                   form(g, a), check(g, e, b), eq(g.face(phi), e, y, b))
    if k == "lam" and a[0] == "pi":
        _, b, c = a
        if e[1] is not b:
            alt = term("pi", e[1], c)
            check(g, e, alt)
            return move(g, e, alt, a)
        q = g.ext(b)
        return save([b, c, e[2], level(g, b), level(q, c)],
                    form(g, b), form(q, c), check(q, e[2], c))
    if k == "shapeLam" and a[0] == "shapePi":
        assert e[1] is a[1] is top
        q = g.shape(top)
        return save([a[2], e[2], level(q, a[2])], context(g),
                    form(q, a[2]), check(q, e[2], a[2]))
    if k == "pair" and a[0] == "sigma":
        _, b, c = a
        q = g.ext(b)
        return save([b, c, *e[1:], level(g, b), level(q, c)],
                    form(g, b), form(q, c), check(g, e[1], b), check(g, e[2], sub(c, e[1])))
    if k == "refl" and a[0] == "id":
        x = e[1]
        b = a[1]
        c = term("id", b, x, x)
        has(g, e, c, "refl", [b, x, level(g, b)], form(g, b), check(g, x, b))
        return move(g, e, c, a)
    if k == "recOr":
        _, p, x, q, y = e
        both = term("disj", p, q)
        i = g.faces.index(both)
        return save([a, x, y, p, q, level(g, a), i], form(g, a),
                    check(g.face(p), x, a), check(g.face(q), y, a),
                    eq(g.face(p).face(q), x, y, a))
    if k == "app" and e[1][0] == "lam" and e[1] not in closed:
        function_type(g, e[1], a)
    return move(g, e, infer(g, e), a)


def sym(g, x, y, a, p):
    return te(g, y, x, a, "termSymm", [x, y, a], p)


def chain(g, x, y, z, a, p, q):
    if x is y:
        return q
    if y is z:
        return p
    return te(g, x, z, a, "termTrans", [x, y, z, a], p, q)


def compose(g, a, c, b, n, p, q):
    return ty(g, a, b, n, "typeTrans", [a, c, b, n], p, q)


def comparison_type(a):
    h = wh(a)
    if h[0] == "pi":
        return term("pi", h[1], comparison_type(h[2]))
    return h


@cache
def eqty(g, a, b, n):
    """Invariant type comparison at one classifier, including alias expansion."""
    if (g, "typeEq", a, b, n) in proven:
        return proven[g, "typeEq", a, b, n]
    if a is b:
        return ty(g, a, b, n, "typeRefl", [a, n], form(g, a, n))
    if wh(a) is not a:
        c, pr = step(g, a, U(n))
        p = ty(g, a, c, n, "codeCongr", [a, c, n], form(g, a, n), form(g, c, n), pr)
        if c is b:
            return p
        return compose(g, a, c, b, n, p, eqty(g, c, b, n))
    if wh(b) is not b:
        return ty(g, a, b, n, "typeSymm", [b, a, n], eqty(g, b, a, n))
    x, y = form(g, a, n), form(g, b, n)
    k = a[0]
    if k == b[0] and k in ("pi", "sigma"):
        _, d, f = a
        _, u, h = b
        q = g.ext(d)
        i = max(level(g, d), level(g, u))
        j = max(level(q, f), level(q, h))
        return ty(g, a, b, n, k+"Congr", [d, u, f, h, i, j, n],
                  form(g, d, i), x, y, eqty(g, d, u, i), eqty(q, f, h, j))
    if k == b[0] == "id":
        _, d, t, u = a
        _, e, v, w = b
        if d is not e and (t is not v or u is not w) and comparison_type(d) is d:
            if comparison_type(e) is not e:
                # Peel redexes at their own carrier first.
                if comparison_type(e) is not d:
                    return ty(g, a, b, n, "typeSymm", [b, a, n], eqty(g, b, a, n))
            else:
                c = term("id", e, t, u)
                return compose(g, a, c, b, n, eqty(g, a, c, n), eqty(g, c, b, n))
        if comparison_type(d) is not d and (t is not v or u is not w):
            def peel(left, right):
                if left is not right:
                    try:
                        return step(g, left, d)
                    except Stuck:
                        pass
                return left, eq(g, left, left, d)
            tt, pt = peel(t, v)
            uu, pu = peel(u, w)
            if (tt, uu) != (t, u):
                c = term("id", d, tt, uu)
                pr = ty(g, a, c, n, "idCongr", [d, d, t, tt, u, uu, n], x, form(g, c, n),
                        eqty(g, d, d, n), pt, pu)
                return compose(g, a, c, b, n, pr, eqty(g, c, b, n))
            if d is e and (wh(v) is not v or wh(w) is not w):
                vv, _ = peel(v, t)
                ww, _ = peel(w, u)
                if (v, w) != (vv, ww):
                    return ty(g, a, b, n, "typeSymm", [b, a, n], eqty(g, b, a, n))
            c = term("id", comparison_type(d), t, u)
            return compose(g, a, c, b, n, eqty(g, a, c, n), eqty(g, c, b, n))
        try:
            return ty(g, a, b, n, "idCongr", [d, e, t, v, u, w, n], x, y,
                      eqty(g, d, e, n), eq(g, t, v, d), eq(g, u, w, d))
        except ArgumentMismatch as gap:
            # For the retract homotopy the mismatch is inside a common
            # operand. Use z ↦ Id D (f z) u (or its right-endpoint version).
            # The checker requires formation of the entire family.
            l, r = gap.args
            index = 2 if t is not v else 3
            def replace(h):
                return term("id", d, h if index == 2 else t, h if index == 3 else u)
            if d is not e or (t is not v and u is not w):
                c = replace(b[index])
                return compose(g, a, c, b, n, eqty(g, a, c, n), eqty(g, c, b, n))
            if a[index] is not l:
                c = replace(l)
                return compose(g, a, c, b, n, eqty(g, a, c, n), eqty(g, c, b, n))
            if b[index] is not r:
                c = replace(r)
                return compose(g, a, c, b, n, eqty(g, a, c, n), eqty(g, c, b, n))
            f = l[1]
            dom = wh(infer(g, f))[1]
            z = app(shift(f), V(0))
            family = term("id", shift(d), z if index == 2 else shift(t),
                          z if index == 3 else shift(u))
            return ty(g, a, b, n, "familyCongr", [dom, family, l[2], r[2], level(g, dom), n],
                      form(g, dom), form(g.ext(dom), family, n), eq(g, l[2], r[2], dom))
    if k == b[0] == "shapePi" and a[1] is b[1] is top:
        return ty(g, a, b, n, "shapeCongr", [a[2], b[2], n],
                  x, y, eqty(g.shape(top), a[2], b[2], n))
    if k == b[0] == "restrict" and a[2] is b[2]:
        _, d, p, t = a
        _, e, _, v = b
        if wh(d) is not d and wh(e) is e:
            return ty(g, a, b, n, "typeSymm", [b, a, n], eqty(g, b, a, n))
        return ty(g, a, b, n, "restrictCongr", [d, e, t, v, p, n], x, y,
                  eqty(g, d, e, n), eq(g.face(p).face(p), t, v, d))
    if k == b[0] == "app" and a[1] is b[1]:
        f = a[1]
        d = wh(infer(g, f))[1]
        fam = app(shift(f), V(0))
        m = level(g, d)
        return ty(g, a, b, n, "familyCongr", [d, fam, a[2], b[2], m, n],
                  form(g, d), form(g.ext(d), fam, n), eq(g, a[2], b[2], d))
    raise ValueError("type equality", pretty(a, 6), pretty(b, 6), n)


def face_index(g, p):
    if p in g.faces:
        return g.faces.index(p)
    return None


def split_face(g):
    for i, p in enumerate(g.faces):
        if p[0] == "disj" and p[1] not in g.faces and p[2] not in g.faces:
            return i, p[1], p[2]
    return None


class ArgumentMismatch(Exception):
    pass


class Stuck(Exception):
    pass


def expose(family, x, target):
    """Expose a codomain before applying a function, retaining its dependency."""
    if sub(family, x) is target:
        return family
    if wh(family) is not family:
        return expose(wh(family), x, target)
    if family[0] == target[0] == "pi":
        d, b = family[1:]
        # Under a lambda the outer argument has index one or higher.
        def align(e, h, depth):
            if inst(e, (x,), None, depth) is h:
                return e
            if wh(e) is not e:
                return align(wh(e), h, depth)
            if e[0] == h[0] == "pi":
                return term("pi", e[1], align(e[2], h[2], depth+1))
            raise Stuck("cannot align family", e, h)
        return term("pi", d, align(b, target[2], 1))
    raise Stuck("different family", sub(family, x), target)


@cache
def step(g, e, a):
    k = e[0]

    def out(y, op, args, *children):
        proof = te(g, e, y, a, op, args, *children)
        if y[0] in ("recOr", "lam", "shapeLam", "pair"):
            has(g, y, a, "rhs", [e, y, a], proof)
        return y, proof

    if k == "app":
        _, f, x = e
        p = function_type(g, f, a)
        assert p[0] == "pi", (f, p)
        _, d, b = p
        if sub(b, x) is not a:
            b = expose(b, x, a)
            assert sub(b, x) is a
            p = term("pi", d, b)
        if f[0] == "lam" and f[1] is d:
            q = g.ext(d)
            h = f[2]
            return out(sub(h, x), "piBeta", [d, b, h, x, level(g, d), level(q, b)],
                       form(g, d), form(q, b), check(q, h, b), check(g, x, d))
        v, proof = step(g, f, p)
        return out(app(v, x), "appCongr", [d, b, f, v, x], proof, check(g, x, d))
    if k == "shapeApp":
        _, f, t = e
        p = wh(infer(g, f))
        _, gate, b = p
        if point(b, t) is not a or gate is not top:
            raise Stuck("different shape family", b, t, a)
        if f[0] == "shapeLam":
            q = g.shape(top)
            y = f[2]
            return out(point(y, t), "shapeBeta", [b, y, t, level(q, b)], context(g),
                       form(q, b), check(q, y, b))
        v, proof = step(g, f, p)
        return out(at(v, t), "shapeAppCongr", [b, f, v, t], proof)
    if k == "recOr":
        _, p, x, q, y = e
        for op, guard, val in [("left", p, x), ("right", q, y)]:
            if guard in g.faces:
                return out(val, op, [a, x, y, p, q, g.faces.index(guard)],
                           check(g, e, a), check(g.face(guard), val, a))
    if k == "coerce" and e[2] is a:
        r, x = e[1][1], e[3]
        _, _, p, y = r
        n = level(g, a)
        i = face_index(g, p)
        if i is not None:
            return out(y, "boundary", [a, y, x, p, n, i], form(g, a),
                       check(g.face(p), y, a), check(g, x, r))
        if ((g, "has", x, a) in proven or x[0] == "lam" or
                (g._replace(faces=()), "has", x, a) in proven):
            return out(x, "forgetIntro", [a, p, y, x, n], form(g, a),
                       form(g, r), check(g, x, r), check(g, x, a))
        v, proof = step(g, x, r)
        return out(forget(r, v), "forgetCongr", [a, p, y, x, v, n], form(g, a),
                   form(g, r), proof)
    raise Stuck(e, a)


@cache
def eq(g, x, y, a):
    """Compare typed terms. Only split on a disjunction in the local context."""
    if (g, "termEq", x, y, a) in proven:
        return proven[g, "termEq", x, y, a]
    if x is y:
        return te(g, x, y, a, "termRefl", [x, a], check(g, x, a))
    if a[0] == "univ":
        return te(g, x, y, a, "codes", [x, y, a[1]], eqty(g, x, y, a[1]))
    for i, p in enumerate(g.faces):
        if p[0] == "eq" and p[2] is z:
            q = term("eq", p[1], o)
            if q in g.faces:
                return te(g, x, y, a, "empty", [a, x, y, p[1], i, g.faces.index(q)],
                          check(g, x, a), check(g, y, a))
    split = split_face(g)
    if split:
        i, p, q = split
        return te(g, x, y, a, "cover", [a, x, y, p, q, i], check(g, x, a),
                  check(g, y, a), eq(g.face(p), x, y, a), eq(g.face(q), x, y, a))
    for left, u in [(True, x), (False, y)]:
        try:
            v, pr = step(g, u, a)
        except Stuck:
            continue
        if left:
            return pr if v is y else chain(g, x, v, y, a, pr, eq(g, v, y, a))
        return chain(g, x, v, y, a, eq(g, x, v, a), sym(g, y, v, a, pr))
    if a[0] == "pi":
        _, d, b = a
        q = g.ext(d)
        check(q, shift(x), shift(a))
        check(q, shift(y), shift(a))
        return te(g, x, y, a, "piEta", [d, b, x, y, level(g, d), level(q, b)],
                  form(g, d), form(q, b), check(g, x, a), check(g, y, a),
                  eq(q, app(shift(x), V(0)), app(shift(y), V(0)), b))
    if a[0] == "shapePi" and a[1] is top:
        q = g.shape(top)
        b = a[2]
        check(q, shift(x, 0, 1), shift(a, 0, 1))
        check(q, shift(y, 0, 1), shift(a, 0, 1))
        return te(g, x, y, a, "shapeEta", [b, x, y, level(q, b)], form(q, b),
                  check(g, x, a), check(g, y, a),
                  eq(q, at(shift(x, 0, 1), C(0)), at(shift(y, 0, 1), C(0)), b))
    if a[0] == "restrict":
        _, d, p, v = a
        return te(g, x, y, a, "restrictExt", [d, p, v, x, y, level(g, d)],
                  form(g, d), form(g, a), check(g, x, a), check(g, y, a),
                  eq(g, forget(a, x), forget(a, y), d))
    if x[0] == y[0] == "app" and x[1] is y[1]:
        raise ArgumentMismatch(x, y)
    raise ValueError("term equality", pretty(x, 6), pretty(y, 6), pretty(a, 6))


def generate(request):
    for j, e in enumerate(request["earlier"][::-1] + [request["root"]]):
        name = e["site"]["id"]["name"]
        body, a = read(e["value"]), read(e["ty"])
        names[body] = name
        print(j, name, len(rows), flush=True)
        form(empty, a)
        proof = check(empty, body, a)
        closed[body] = (a, proof)
        roots.append(proof)
    print("done", len(rows))


def dump(path):
    exprs, ctxs, nodes = [], [], []
    needed = set(roots)
    for i in reversed(range(len(rows))):
        if i in needed:
            needed.update(rows[i][3])

    @cache
    def code(x):
        if isinstance(x, int):
            return x
        args = list(map(code, x[1:]))
        exprs.append((x[0], args))
        return len(exprs)-1

    @cache
    def index(g):
        ctxs.append((g.cubes, list(map(code, g.faces)), list(map(code, g.types))))
        return len(ctxs)-1

    ids = {}
    for i in sorted(needed):
        op, g, args, children = rows[i]
        ids[i] = len(nodes)
        nodes.append((op, index(g), [code(x) for x in args], [ids[j] for j in children]))
    data = {"syntax": exprs, "contexts": ctxs, "steps": nodes, "roots": [ids[i] for i in roots]}
    with open(path, "w", encoding="utf-8", newline="\n") as f:
        json.dump(data, f, separators=(",", ":"))
        f.write("\n")
    print(f"{len(exprs)} terms, {len(ctxs)} contexts, {len(nodes)} reachable steps, {len(roots)} roots")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("request")
    parser.add_argument("output")
    args = parser.parse_args()
    with open(args.request, encoding="utf-8") as f:
        generate(json.load(f))
    dump(args.output)
