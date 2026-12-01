"""Independent lexical binding of a pinned Comparator transcript to a theorem.

Consumes already produced text. Never invokes Comparator. Parsed export roots
are not a kernel axiom audit or authenticated runtime provenance.
"""
import re

EXPORT = re.compile(r"^Exporting #\[([^\]\n]+)\] from ([\w.]+)\s*$", re.M)
AXIOM = re.compile(r"'([\w.]+)' depends on axioms:\s*\[([^\]]*)\]", re.M)
AXIOM_FREE = re.compile(r"'([\w.]+)' does not depend on any axioms\b", re.M)
KERNEL = "Lean default kernel accepts the solution"
PASS = "Your solution is okay!"


def split_names(raw):
    return [entry.strip() for entry in raw.split(",") if entry.strip()]


def parse_endpoint_log(text, challenge, solution, theorem, *, allowed_axioms, other_theorems=()):
    exports = [(m.group(2), split_names(m.group(1)), m.start()) for m in EXPORT.finditer(text)]
    if [module for module, _, _ in exports] != [challenge, solution]:
        raise ValueError("expected ordered challenge/solution exporter modules")
    for module, roots, _ in exports:
        if roots.count(theorem) != 1 or set(roots) & set(other_theorems):
            raise ValueError(f"wrong theorem in exporter record for {module}")
    lines = [(m.group(), m.start()) for m in re.finditer(
        rf"^(?:{re.escape(KERNEL)}|{re.escape(PASS)})\s*$", text, re.M)]
    if ([val.strip() for val, _ in lines] != [KERNEL, PASS]
            or not exports[-1][2] < lines[0][1] < lines[1][1]):
        raise ValueError("missing, duplicate or misordered terminal diagnostics")
    if re.search(r"^\s*Illegal axiom detected\b", text, re.M):
        raise ValueError("incompatible illegal-axiom diagnostic")
    exact = [set(split_names(m.group(2))) for m in AXIOM.finditer(text) if m.group(1) == theorem]
    exact += [set() for m in AXIOM_FREE.finditer(text) if m.group(1) == theorem]
    if any(not a <= set(allowed_axioms) for a in exact):
        raise ValueError("unexpected endpoint axiom")
    if any(a != exact[0] for a in exact[1:]):
        raise ValueError("contradictory endpoint axiom reports")
    return {
        "exported_modules": [challenge, solution],
        "exported_theorem": theorem,
        "endpoint_axiom_report": sorted(exact[0]) if exact else None,
        "axiom_scope": "expected_theorem_log_only" if exact else "not_printed_in_this_log",
    }
