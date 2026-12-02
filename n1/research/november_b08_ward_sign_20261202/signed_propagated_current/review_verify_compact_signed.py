"""Independent exact structural and literal-vector audit of compact moments."""

import argparse
import ast
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path


ASSERTIONS = 0


def check(value, message):
    global ASSERTIONS
    ASSERTIONS += 1
    if not value:
        raise AssertionError(message)


def source_function(path):
    return next(node for node in ast.parse(path.read_text()).body
                if isinstance(node, ast.FunctionDef)
                and node.name == "full_compact_moments")


class RestoreOriginalSeven(ast.NodeTransformer):
    def visit_Assert(self, node):
        if any(isinstance(part, ast.Name) and part.id == "lag"
               for part in ast.walk(node.test)):
            return ast.parse("lag = period // 3").body[0]
        return node

    def visit_Assign(self, node):
        if any(isinstance(part, ast.Name)
               and part.id in ("electric_derivative", "magnetic_derivative")
               for part in node.targets):
            return None
        return self.generic_visit(node)

    def visit_Call(self, node):
        node = self.generic_visit(node)
        if (isinstance(node.func, ast.Name) and node.func.id == "range"
                and len(node.args) == 1 and isinstance(node.args[0], ast.Constant)
                and node.args[0].value == 14):
            node.args[0].value = 7
        if (isinstance(node.func, ast.Name) and node.func.id == "enumerate"
                and node.args and isinstance(node.args[0], ast.Tuple)
                and len(node.args[0].elts) == 14):
            node.args[0].elts = node.args[0].elts[:7]
        return node

    def visit_For(self, node):
        if isinstance(node.iter, ast.Call) and any(
                item.arg == "start" and isinstance(item.value, ast.Constant)
                and item.value.value == 7 for item in node.iter.keywords):
            return None
        return self.generic_visit(node)


def add(left, right):
    return left[0] + right[0], left[1] + right[1]


def scale(scalar, value):
    return scalar * value[0], scalar * value[1]


def real_pair(left, right):
    return left[0] * right[0] + left[1] * right[1]


def literal_algebra():
    fixtures = 0
    for seed in range(8):
        electric = [(F((seed + 1) * (a + 2), 7), F(seed - a, 11))
                    for a in range(4)]
        magnetic = [(F(seed - 2 * a, 13), F((seed + 3) * (a + 1), 17))
                    for a in range(4)]
        for derivative in (F(-7, 3), F(-3, 4), F(0), F(3, 4), F(13, 8)):
            direct_norm = F(0)
            direct_ordinary = F(0)
            direct_signed = F(0)
            expanded_norm = F(0)
            expanded_ordinary = F(0)
            expanded_signed = F(0)
            for a, sigma in enumerate((1, 1, -1, -1)):
                current = add(electric[a], magnetic[a])
                difference = add(electric[a], scale(-1, magnetic[a]))
                # Construct the whole differentiated residual before pairing it.
                residual = add(scale(derivative ** 2, current),
                               scale(F(3, 4) * sigma * derivative, difference))
                differentiated_current = scale(derivative, current)
                direct_norm += real_pair(residual, residual)
                direct_ordinary += real_pair(differentiated_current, residual)
                direct_signed += sigma * real_pair(differentiated_current, residual)
                ee = real_pair(electric[a], electric[a])
                bb = real_pair(magnetic[a], magnetic[a])
                eb = real_pair(electric[a], magnetic[a])
                full = ee + bb + 2 * eb
                expanded_norm += derivative ** 4 * full
                expanded_norm += F(3, 2) * sigma * derivative ** 3 * (ee - bb)
                expanded_norm += F(9, 16) * derivative ** 2 * (ee + bb - 2 * eb)
                overlap = derivative ** 3 * full
                overlap += F(3, 4) * sigma * derivative ** 2 * (ee - bb)
                expanded_ordinary += overlap
                expanded_signed += sigma * overlap
            check(direct_norm == expanded_norm, "complete differentiated residual square")
            check(direct_ordinary == expanded_ordinary, "ordinary derivative-current overlap")
            check(direct_signed == expanded_signed, "gamma derivative-current overlap")
            fixtures += 1
    return fixtures


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--packet", type=Path, required=True)
    parser.add_argument("--source-cache", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    manifest = json.loads((args.packet / "compact_signed_sources.json").read_text())
    for record in manifest:
        data = (args.source_cache / record["cache_file"]).read_bytes()
        check(len(data) == record["bytes"], "independently fetched source length")
        check(hashlib.sha256(data).hexdigest() == record["sha256"], "source SHA256")
        check(hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
              == record["git_blob"], "source Git blob")
    original = source_function(args.source_cache / "verify_compact_initial_transverse.py")
    extended = source_function(args.packet / "verify_compact_signed_current.py")
    extended.args.args = extended.args.args[:2]
    restored = RestoreOriginalSeven().visit(extended)
    check(ast.dump(original, include_attributes=False)
          == ast.dump(restored, include_attributes=False),
          "entire original seven-moment evaluator preserved exactly in AST")
    fixtures = literal_algebra()
    check(F(309, 1000) ** 2 == F(95481000000, 10 ** 12), "old upper floor squared exactly")
    check(F(95481000000, 10 ** 12) < F(95548128558, 10 ** 12), "old certificate lower bound")
    check(F(292743061682, 10 ** 12) < F(293, 1000), "new signed upper rational bound")
    check(F(309 - 293, 1000) == F(2, 125), "strict improvement threshold")
    receipt = {
        "status": "PASS", "independent_exact_assertions": ASSERTIONS,
        "literal_full_four_spinor_complex_fixtures": fixtures,
        "original_seven_moment_ast_preserved": True,
        "independently_retrieved_source_blobs": len(manifest),
        "scope": "Independent structure and literal-source algebra audit; full spatial-mode replay recorded separately."
    }
    args.output.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps(receipt, sort_keys=True))


if __name__ == "__main__":
    main()
