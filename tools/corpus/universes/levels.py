"""Recover and replay small level-constraint batches outside the kernel."""

from itertools import product


ZERO = ("zero",)


def variable(name):
    return ("var", name)


def succ(level):
    return ("succ", level)


def maximum(left, right):
    return ("max", left, right)


def evaluate(level, values):
    match level:
        case ("zero",):
            return 0
        case ("var", name):
            return values[name]
        case ("succ", base):
            return evaluate(base, values) + 1
        case ("max", left, right):
            return max(evaluate(left, values), evaluate(right, values))
        case _:
            raise ValueError(f"invalid level: {level}")


def satisfied(constraint, values):
    left = evaluate(constraint["left"], values)
    right = evaluate(constraint["right"], values)
    return left == right if constraint["relation"] == "eq" else left <= right


class Batch:
    def __init__(self):
        self.names = []
        self.constraints = []
        self.levels = []

    def fresh(self, name):
        if name in self.names:
            raise ValueError(f"repeated level variable: {name}")
        self.names.append(name)
        level = variable(name)
        self.inventory(level)
        return level

    def inventory(self, level):
        if level not in self.levels:
            self.levels.append(level)
        return level

    def add(self, left, relation, right, reason, source):
        self.inventory(left)
        self.inventory(right)
        self.constraints.append({"left": left, "relation": relation, "right": right,
                                 "reason": reason, "source": source})

    def candidate(self, bound):
        for combination in product(range(bound + 1), repeat=len(self.names)):
            values = dict(zip(self.names, combination, strict=True))
            if all(satisfied(constraint, values) for constraint in self.constraints):
                height = max((evaluate(level, values) + 1 for level in self.levels), default=0)
                return {"status": "valuation_found", "values": values, "height": height, "search_bound": bound}
        return {"status": "no_valuation_within_bound", "search_bound": bound}

    def record(self, bound):
        return {"variables": self.names, "levels": self.levels, "constraints": self.constraints,
                "candidate": self.candidate(bound)}


def lean_level(level, indices):
    match level:
        case ("zero",):
            return ".zero"
        case ("var", name):
            return f"(.var {indices[name]})"
        case ("succ", base):
            return f"(.succ {lean_level(base, indices)})"
        case ("max", left, right):
            return f"(.max {lean_level(left, indices)} {lean_level(right, indices)})"
        case _:
            raise ValueError(f"invalid level: {level}")


def lean_batch(name, batch):
    """Replay the generated candidate, with the actual extracted level inventory."""
    positions = {var: i for i, var in enumerate(batch["variables"])}
    declarations = [f"private def {name}Constraints : List LevelConstraint := ["]
    for constraint in batch["constraints"]:
        left = lean_level(constraint["left"], positions)
        right = lean_level(constraint["right"], positions)
        declarations.append(f"  .{constraint['relation']} {left} {right},")
    if batch["constraints"]:
        declarations[-1] = declarations[-1].removesuffix(",")
    declarations.append("]")
    inventory = ", ".join(lean_level(level, positions) for level in batch["levels"])
    declarations.append(f"private def {name}Levels : List Level := [{inventory}]")
    declarations.append(f"private def {name}Arity : Nat := {len(positions)}")
    candidate = batch["candidate"]
    if candidate["status"] == "valuation_found":
        values = ", ".join(str(candidate["values"][var]) for var in positions)
        declarations.extend([
            f"private def {name}Values : List Nat := [{values}]",
            f"private def {name}Valuation (i : Nat) : Nat := {name}Values[i]?.getD 0",
            f"private def {name}Height : Nat := {candidate['height']}",
            f"example : checkUniverseBounds {name}Arity {name}Valuation {name}Constraints",
            f"    {name}Height {name}Levels = true := by decide",
        ])
    return "\n".join(declarations)
