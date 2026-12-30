"""Pin the one-probe sources before importing their inventory helpers."""

from hashlib import sha256
from pathlib import Path
import re
import subprocess
from types import SimpleNamespace

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
WARD = HERE.parent / "mass_gap_u13_axial_imbalance_20261230"
PIN = "77716e5691abaab7f3819a5102a703f2797b8aa9"
LOCK = "46b140162adc752025ba56500af1c6f52f6417abc6ed91df2f435a5fca7ef521"
DRIVER = HERE.parent / "gap_of_theory_20261227" / "Replay.lean"
DRIVER_SHA = "3308f5939df3add0b4bc408e6719f9056d9385948560408fb86aaa7d5a433ad9"
UPSTREAM = (236, 1398)
LOCAL = (47, 163, 237)
TARGET = "TransportAll"
PREFIX = "XuGap.LocalIndex."


def check(truth, problem):
    if not truth:
        raise ValueError(problem)


def digest(b):
    return sha256(b).hexdigest()


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def same_files(git_check):
    files = sorted([*WARD.glob("*.lean"), WARD / "verify.py", WARD / "inputs.json"])
    records = {path: path.read_bytes() for path in files}
    index = "".join(f"{digest(raw)} {path.name}\n" for path, raw in records.items())
    check((len(records), digest(index.encode())) == (68, LOCK), "one-probe lock")
    check(digest(DRIVER.read_bytes()) == DRIVER_SHA, DRIVER)
    if git_check:
        for path, raw in [*records.items(), (DRIVER, DRIVER.read_bytes())]:
            check(raw == git("show", PIN + ":" + path.relative_to(ROOT).as_posix()), path)
    return records[WARD / "verify.py"]


def locked(git_check=True):
    code = same_files(git_check)
    path = str(WARD / "verify.py")
    scope = dict(__name__="Ward", __file__=path)
    exec(compile(code, path, "exec"), scope)
    return SimpleNamespace(**scope)


def analyze(path, raw):
    source = raw.decode()
    text = re.sub(r"/-.*?-/|--[^\n]*", "", source, flags=re.S)
    check(path.stem.startswith("Transport") and re.fullmatch("[A-Za-z]+", path.stem), path)
    check(not re.search(r"\b(sorry|admit|axiom|unsafe|partial|native_decide|run_tac|"
                        r"run_cmd|opaque|extern|implemented_by|elab|macro|initialize)\b", text), path)
    check(re.findall(r"^namespace (.*)$", text, re.M) == ["XuGap.LocalIndex"], path)
    check(text.rstrip().endswith("end XuGap.LocalIndex\nend"), path)
    options = set(re.findall("^set_option (.*)$", text, re.M))
    check(options <= {"maxHeartbeats 850000", "maxRecDepth 4500",
                      "synthInstance.maxHeartbeats 160000"}, path)
    decl = re.findall(r"^(def|theorem|structure) (\w+)\b", text, re.M)
    expected = {PREFIX + name: kind for kind, name in decl}
    printed = re.findall(r"^#print axioms (\S+)$", text, re.M)
    check(len(decl) == len(expected) == len(printed) > 0 and set(printed) == set(expected), path)
    imports = re.findall("^import (.*)$", text, re.M)
    check(imports and all(m == "Mathlib" or re.fullmatch(r"XuGap\.\w+", m) for m in imports), path)
    return expected, {m[6:] for m in imports if m.startswith("XuGap.")}


def visit(graph, root):
    done, stack = set(), set()

    def descend(name):
        if name in done:
            return
        check(name in graph and name not in stack, name)
        stack.add(name)
        for dep in sorted(graph[name]):
            descend(dep)
        stack.remove(name)
        done.add(name)

    descend(root)
    return done


def inventory(ward, git_check=True):
    raw, reports, imports, _, _ = ward.inventory(git_check)
    pool = set(raw)
    local, kinds, owners = set(), {}, {}
    seen = set().union(*reports.values())
    for path in sorted(HERE.glob("*.lean")):
        name = path.stem
        check(name not in raw, name)
        raw[name] = path.read_bytes()
        decl, imports[name] = analyze(path, raw[name])
        reports[name] = set(decl)
        check(not seen.intersection(decl), path)
        seen.update(decl)
        kinds.update(decl)
        owners.update({item: name for item in decl})
        local.add(name)
    check(not any(HERE.glob("*.olean")), "object in source directory")
    n = (len(local), list(kinds.values()).count("theorem"), len(kinds))
    check(n == LOCAL, n)
    used = visit(imports, TARGET)
    check(local <= used, local - used)
    inputs = used & pool
    n = (len(inputs), sum(len(reports[m]) for m in inputs))
    check(n == UPSTREAM, n)
    for name in pool - inputs:
        del raw[name], reports[name], imports[name]
    print(f"Reachable {len(inputs)} inputs, {n[1]} reports, {len(local)} new modules, "
          f"{len(kinds)} new reports", flush=True)
    return SimpleNamespace(raw=raw, reports=reports, imports=imports, local=local,
                           inputs=inputs, owners=owners, kinds=kinds)

# The optional intake in the main statement, including its own import shim.
GRAPH = "99e6d7ae646e67eaa47b7527776f901be300a7b6"
FIELDS = "LatticeGap.Fields"
SHIM = "CommonFieldsInput"


def lattice_files(data, git_check=True):
    def load(rel, expected):
        path = HERE.parent / rel
        raw = path.read_bytes()
        check(digest(raw) == expected, path)
        if git_check:
            check(raw == git("show", GRAPH + ":" + path.relative_to(ROOT).as_posix()), path)
        return raw

    actual = load("lattice_gap_statement_20261229/LatticeGap/Fields.lean",
                  "c3213dfe6c3342440db022ba8d0ab9001be67249165b95b5bf7a48006a66a531")
    shim = load("lattice_gap_dag_20261229/Shims/CommonFieldsInput.lean",
                "ceadd763215559aee385e3f5555397c5bc386c8f79f6bdbb694deb8b322dd773")
    # Require byte identity of the entire declaration text, before running Lean.
    before = data.raw[SHIM]
    first = b"import XuGap.ActualU1FiniteInput\n"
    suffix = before[before.index(b"#print axioms "):]
    body = before[before.index(first):]
    check(actual == b"import Mathlib\n" + body[:-len(suffix)-1], "different lattice declarations")
    check(shim == b"import LatticeGap.Fields\n", "different graph shim")
    check(data.imports[SHIM] == {"ActualU1FiniteInput"} and len(data.reports[SHIM]) == 39,
          "shim inputs")
    data.raw[SHIM], data.raw[FIELDS] = shim, actual
    data.imports[SHIM], data.imports[FIELDS] = {FIELDS}, {"ActualU1FiniteInput"}
    data.reports[FIELDS] = set()
    data.inputs.add(FIELDS)
    check(visit(data.imports, TARGET) == set(data.raw), "reachability after import change")
    print(f"Using original lattice fields, graph shim and {len(data.inputs)} total inputs", flush=True)


def module(name):
    return name if name == FIELDS else "XuGap." + name
