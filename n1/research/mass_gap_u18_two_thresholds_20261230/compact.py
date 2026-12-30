"""Optional, reproducible input transformation for a smaller Lean build.

The default verifier does not use this module. Before calling compact(),
the verifier checks the entire source graph and the same pinned bytes.
The two manifests describe the Mathlib imports and a partial partition
of older proofs. A row gives the order in one Lean file. Every new proof
keeps its own module. Only imports and report commands can change there.

Older standalone qualified #print axioms requests are collected and
checked in a single traversal of their raw dependency union. All new
files have their individual reports rerun in the application check.
A shared import environment can affect elaboration. A successful check
here is evidence about this build, not a full upstream rebuild.
"""

import hashlib
import json
import re
from graphlib import TopologicalSorter
from pathlib import Path

HERE = Path(__file__).resolve().parent
HEADER = rb"^import ([\w.]+)[ \t]*$"
GROUP = "Batch.B"
SUBSET = "SectorImports"
# Direct imports of the period and joint-fit proofs outside the shared manifest.
DIRECT = {
    "Mathlib.Analysis.Convex.Radon",
    "Mathlib.Analysis.Normed.Module.Convex",
    "Mathlib.Analysis.NormedSpace.Multilinear.Basic",
    "Mathlib.Data.Complex.FiniteDimensional",
    "Mathlib.LinearAlgebra.Basis.VectorSpace",
    "Mathlib.Topology.Baire.BaireMeasurable",
}
# Submodules needed only to narrow a particular whole-Mathlib import.
LOCAL = {
    "GoT.Defs": ["Mathlib.Data.Fintype.Parity"],
    "GoT.Lib.Point": ["Mathlib.Analysis.CStarAlgebra.Module.Constructions"],
    "GoT.Proof.StaticField": ["Mathlib.Analysis.Calculus.ParametricIntervalIntegral",
                               "Mathlib.Analysis.CStarAlgebra.Module.Constructions"],
    "GoT.Proof.VacuumValue": ["Mathlib.Analysis.Calculus.ParametricIntervalIntegral",
                               "Mathlib.Analysis.CStarAlgebra.Module.Constructions"],
    "GoT.Proof.TransferSupport": ["Mathlib.Analysis.CStarAlgebra.Module.Constructions"],
    "LatticeDag.Split.Charges.MatrixFlow": ["Mathlib.LinearAlgebra.Charpoly.Basic"],
    "LatticeDag.Compact": ["Mathlib.LinearAlgebra.Multilinear.FiniteDimensional"],
    "LatticeDag.SectorNodes": ["Mathlib.LinearAlgebra.Multilinear.FiniteDimensional",
                               "Mathlib.Tactic.DeriveCountable"],
    "LatticeDag.Split.Ring.Frame": ["Mathlib.RingTheory.MvPolynomial.Homogeneous"],
    "LatticeDag.Split.Ring.FreeModel": ["Mathlib.Data.Pi.Interval"],
    "WardLib.Sl2Highest": ["Mathlib.Topology.Algebra.MvPolynomial"],
    "WardLib.PolyFin": ["Mathlib.Topology.Algebra.MvPolynomial", "Mathlib.Algebra.MvPolynomial.Funext"],
}
# Intermediate steps to the whole Mathlib import in the original, ungrouped graph.
THROUGH = {
    "GoT.Lib.Point": ["GoT.Compat"],
    "GoT.Proof.StaticField": ["GoT.Compat"],
    "GoT.Proof.VacuumValue": ["GoT.Compat"],
    "GoT.Proof.TransferSupport": ["GoT.Compat"],
    "LatticeDag.Compact": ["LatticeGap.Checks.Dim", "LatticeGap.Final", "LatticeGap.Limit",
                           "LatticeGap.Fields"],
    "LatticeDag.SectorNodes": ["GoT.Lib.Point", "GoT.Compat"],
    "LatticeDag.Split.Ring.Frame": ["LatticeDag.Ring", "WardLib.Sl2Highest", "WardLib.Sl2Weight",
                                    "WardDag.Terms", "GoT.Lib.Curl", "GoT.Compat"],
    "LatticeDag.Split.Ring.FreeModel": ["LatticeDag.Split.Ring.Frame", "LatticeDag.Ring",
                                        "WardLib.Sl2Highest", "WardLib.Sl2Weight", "WardDag.Terms",
                                        "GoT.Lib.Curl", "GoT.Compat"],
    "WardLib.Sl2Highest": ["WardLib.Sl2Weight", "WardDag.Terms", "GoT.Lib.Curl", "GoT.Compat"],
    "WardLib.PolyFin": ["WardLib.Tens"],
}
# The additive Haar no-atoms instance has size 148 in this group.
SYNTH_SIZE = {"XuGap.RadialDirection": 256}


def check(condition, message):
    if not condition:
        raise ValueError(message)


def imports(data):
    names = [m.decode() for m in re.findall(HEADER, data, re.M)]
    check(names == re.findall(r"^import (\S+)", data.decode(), re.M), "unexpected import syntax")
    return names


def depth(data):
    """Some inputs end in a single open noncomputable section."""
    commands = re.findall(rb"^(?:noncomputable )?(?:section|namespace|end)\b[^\n]*", data, re.M)
    return sum(-1 if x.startswith(b"end") else 1 for x in commands)


# Only an entire single-line diagnostic with a qualified name.
# Do not match attributes, unqualified names, trailing comments or
# alternate syntax. The source scanner has already seen the originals.
PRINT = re.compile(r"^#print axioms ([\w']+(?:\.[\w']+)+)[ \t]*$", re.M)


def deferred(texts):
    return sorted({n for name, text in texts.items() if not name.startswith("SectorGap.")
                   for n in PRINT.findall(text.decode("utf-8"))})


def fold_reports(source):
    text = source.decode("utf-8")
    return PRINT.sub(lambda match: "-- " + match[0], text).encode("utf-8")


def narrow(texts):
    modules = (HERE / "mathlib.txt").read_text().split()
    check(modules == sorted(set(modules)), "Mathlib manifest order")
    check(all(re.fullmatch(r"Mathlib(\.\w+)+", m) for m in modules), "expected a Mathlib submodule")
    check(SUBSET not in texts, "import collision")
    changed = {
        name: fold_reports(source).replace(
            b"import Mathlib\n", f"import {SUBSET}\n".encode()
        ).replace(b"import Mathlib.Tactic\n", b"import Mathlib.Tactic.NormNum\n")
        for name, source in texts.items()
    }
    changed[SUBSET] = "".join(f"import {m}\n" for m in modules).encode()
    for name, extra in LOCAL.items():
        chain = [name, *THROUGH.get(name, ()), "Mathlib"]
        for parent, child in zip(chain, chain[1:]):
            check(child in imports(texts[parent]), f"missing import {parent} -> {child}")
        check(all(re.fullmatch(r"Mathlib(\.\w+)+", m) for m in extra), "invalid local import")
        changed[name] = "".join(f"import {m}\n" for m in extra).encode() + changed[name]
    required = {m for t in changed.values() for m in imports(t) if m.split(".")[0] == "Mathlib"}
    expected = set(modules).union(DIRECT, *LOCAL.values())
    check(required == expected, f"unlisted imports {required - expected}")
    return changed


def compact(texts):
    texts = narrow(texts)
    mapping, groups = {}, {}
    for row in (HERE / "groups.txt").read_text().splitlines():
        chunk = row.split()
        check(len(chunk) >= 2, "empty or singleton group")
        group = GROUP + hashlib.sha256("\n".join(chunk).encode()).hexdigest()[:16]
        check(group not in groups and group not in texts, "duplicate group")
        groups[group] = chunk
        for name in chunk:
            check(name not in mapping and name in texts, f"duplicate or unknown module {name}")
            check(not name.startswith("SectorGap.") and name != SUBSET, f"attempt to group {name}")
            mapping[name] = group

    def rename(name):
        return mapping.get(name, name)

    def redirect(match):
        return b"import " + rename(match[1].decode()).encode()

    out = {
        m: re.sub(HEADER, redirect, t, flags=re.M)
        for m, t in sorted(texts.items()) if m not in mapping
    }
    # Lean needs the SMul projection on both sides of norm_smul_le
    # to match before it can infer the operator space. Limit the
    # priority change to one declaration, including no later imports.
    name = "WardLib.FieldsForm"
    head = b"theorem bl_growth (PB : Stmt.PointBlocks)"
    check(out[name].count(head) == 1, "unexpected bl_growth declaration")
    out[name] = out[name].replace(
        head, b"attribute [local instance 2000] SMulZeroClass.toSMul in\n" + head
    )
    for group, chunk in groups.items():
        header, done, body = {}, set(), []
        for name in chunk:
            text = texts[name]
            check(b"private " not in text, f"private declaration in {name}")
            for dep in imports(text):
                dest = rename(dep)
                if dest != group:
                    header[dest] = True
                else:
                    check(dep in done, f"illegal order {name} {dep}")
            extra = depth(text)
            check(extra in (0, 1), f"unexpected scopes in {name}")
            source = re.sub(HEADER, rb"-- import \1", text, flags=re.M)
            prefix = b"\n-- " + name.encode() + b"\nsection\n"
            if name in SYNTH_SIZE:
                prefix += f"set_option synthInstance.maxSize {SYNTH_SIZE[name]}\n".encode()
            if name == "GoT.Proof.StaticField":
                # In the restricted environment the final simp in even_scalar
                # finds the scalar law on the right but misses it on the left.
                prefix += b"attribute [local simp] inner_smul_left\n"
            body.append(prefix + source + b"\n" + b"end\n" * (extra + 1))
            done.add(name)
        out[group] = b"".join(b"import " + m.encode() + b"\n" for m in header) + b"".join(body)

    imported = {m: imports(t) for m, t in out.items()}
    graph = {m: [dep for dep in ds if dep in out] for m, ds in imported.items()}
    list(TopologicalSorter(graph).static_order())
    for name, text in texts.items():
        group = rename(name)
        for dep in imports(text):
            check(rename(dep) == group or rename(dep) in imported[group], f"lost import {name} {dep}")
    print(f"Compact graph of {len(out)} modules, {len(groups)} groups for {len(mapping)} inputs.",
          flush=True)
    return out, graph, rename


def libraries(got, texts):
    """Same package revision check as GoT, with individual Mathlib oleans."""
    paths = []
    for pkg in json.loads((got.PROJECT / "lake-manifest.json").read_bytes())["packages"]:
        directory = got.PROJECT / ".lake/packages" / pkg["name"]
        check(got.run(["git", "rev-parse", "HEAD"], directory) == (0, pkg["rev"]),
              f"package mismatch for {pkg['name']}")
        lib = directory / ".lake/build/lib/lean"
        if lib.is_dir():
            paths.append(lib.resolve())
    for m in sorted(set(imports(texts[SUBSET])).union(DIRECT, *LOCAL.values())):
        obj = Path(*m.split(".")).with_suffix(".olean")
        check(sum((d / obj).is_file() for d in paths) == 1, f"missing or ambiguous {m}")
    return paths
