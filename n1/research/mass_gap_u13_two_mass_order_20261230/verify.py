"""Replay the two-mass order test on the physical link space."""
import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from hashlib import sha1, sha256
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PROJECT = HERE.parent / "mass_gap_formal_20261227"
REVISIONS = {'finite': '00127d9dee63e326ffd064cd3e2f9d3d77dc93bc', 'gram': '2476233047e956928bff0bae7ad141cf84db8288', 'adapter': '00127d9dee63e326ffd064cd3e2f9d3d77dc93bc', 'fields': '00127d9dee63e326ffd064cd3e2f9d3d77dc93bc', 'contact': '211ec8ecc1457fa4759f61ccbab9b4d78cdc5218', 'defect': '49942a5e9f960c2560bf97f7267d6b66828bf15b', 'imbalance': '3975e02f2af85dbd8c9c802355585a205e80a2bc', 'resolvent': 'a9215e8a6d6aff4ee02d1373efcc92fbc38b61bf'}
INDEX = "8db1e2e38cae22b324ff19c4b19441e96e183b4c221e3c3f8fa41adda34c598a"
LAKE = "ec1966ab8f22b56651b761eac18629b7cdea63d1e1976f682c09c43b35d5c936"
TOOLCHAIN = "55e97be96000b5e9e290c9e74482e5e317861499a5540353ce845471bded8cea"
LOCAL = (36, 117, 152)
REPORT = re.compile(r"'([\w.']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def check(ok, key):
    if not ok:
        raise ValueError(key)


def run(path, *args, env=None):
    p = subprocess.run(args, cwd=path, env=env, capture_output=True, text=True,
                       timeout=int(os.environ.get("LEAN_REPLAY_TIMEOUT", "14400")))
    if p.returncode or p.stderr.strip():
        raise RuntimeError(f"{args}\n{p.stdout}\n{p.stderr}")
    return p.stdout.strip()


def pinned(path, digest):
    data = path.read_bytes()
    check(sha256(data).hexdigest() == digest, path)
    return data


def audit_names(plain, local):
    ns, expected, printed, count = [], set(), [], 0
    for kind, name in re.findall(
            r"^(?:scoped )?(namespace|end|theorem|lemma|def|structure|inductive|abbrev|instance|#print axioms) ([\w.']+)",
            plain, re.M):
        if kind == "namespace":
            ns.append(name)
        elif kind == "end":
            if ns and ns[-1] == name:
                ns.pop()
        elif kind == "#print axioms":
            printed.append(name if name.startswith("XuGap.") else ".".join(ns+[name]))
        elif local:
            ident = ".".join(ns+[name])
            check(ident.startswith("XuGap.WardMassOrder.") and ident not in expected, ident)
            expected.add(ident)
            count += kind in {"theorem", "lemma"}
    check(printed and len(set(printed)) == len(printed), printed[:2])
    if local:
        check(not ns and expected == set(printed), (ns, expected ^ set(printed)))
    return set(printed), count


def fullfields(data):
    """Replace the broad imports, then append an audit of the original declarations."""
    imports = (b"import Mathlib.Algebra.FreeAlgebra\n"
               b"import Mathlib.Analysis.Calculus.ContDiff.Basic\n"
               b"import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic\n"
               b"import Mathlib.Analysis.InnerProductSpace.PiL2\n")
    text = (imports+data[data.index(b"import XuGap.ActualU1FiniteInput\n"):]).decode()
    names, stack = [], []
    for kind, n in re.findall(
            r"^(namespace|end|theorem|lemma|def|structure|instance|abbrev|inductive) ([\w.']+)",
            text, re.M):
        if kind == "namespace":
            stack.append(n)
        elif kind == "end":
            check(stack and stack.pop() == n, n)
        else:
            names.append(".".join(stack+[n]))
    check(not stack, stack)
    return (text+"\n"+"".join("#print axioms "+s+"\n" for s in names)).encode()


def inventory(git=False):
    data = json.loads(pinned(HERE / "inputs.json", INDEX))
    check(data["revisions"] == REVISIONS, "wrong input commits")
    trees = {}
    if git:
        for commit in sorted(set(REVISIONS.values())):
            tree = {}
            for line in run(ROOT, "git", "ls-tree", "-r", commit, "--", "n1/research").splitlines():
                meta, path = line.split("\t", 1)
                tree[path] = meta.split()[2]
            trees[commit] = tree
    source, reports, deps, seen, local = {}, {}, {}, set(), set()

    def add(path, raw, fresh):
        name = path.stem
        check(re.fullmatch(r"[a-zA-Z0-9]+", name) and name not in source, name)
        plain = re.sub(r"/-.*?-/|--[^\n]*", "", raw.decode("utf-8"), flags=re.S)
        if fresh:
            check(not re.search(r"\b(sorry|admit|axiom|unsafe|partial|native_decide|run_tac|run_cmd|opaque|extern)\b",
                                plain), name)
            local.add(name)
        names, count = audit_names(plain, fresh)
        check(not (names & seen), names & seen)
        seen.update(names)
        reports[name] = names
        source[name] = raw
        deps[name] = set()
        for module in re.findall(r"^import ([^\n]+)$", plain, re.M):
            check(re.fullmatch(r"(XuGap|Mathlib)\.[\w.]+", module), module)
            if module.startswith("XuGap."):
                deps[name].add(module[6:])
        return count

    groups = {}
    for record in data["modules"]:
        path = ROOT / record["path"]
        check(path.suffix == ".lean" and HERE.parent in path.resolve().parents, path)
        if git:
            check(trees[REVISIONS[record["group"]]].get(record["path"]) == record["blob"], path)
        raw = pinned(path, record["sha256"])
        check(sha1(f"blob {len(raw)}\0".encode()+raw).hexdigest() == record["blob"], path)
        if record["group"] == "fields":
            check(path.name == "Fields.lean" and record["module"] == "CommonFieldsInput", path)
            raw = fullfields(raw)
            check(sha256(raw).hexdigest() == data["fields"], "field adapter")
            path = Path("CommonFieldsInput.lean")
        check(record["module"] == path.stem, path)
        add(path, raw, False)
        cnt = len(reports[path.stem])
        check(cnt == record["checks"], path)
        k, r = groups.get(record["group"], (0, 0))
        groups[record["group"]] = (k+1, r+cnt)
    check(groups == {'finite': (102, 740), 'gram': (43, 212), 'adapter': (3, 16), 'fields': (1, 39), 'contact': (17, 73), 'defect': (23, 111), 'imbalance': (56, 240), 'resolvent': (16, 96)}, groups)
    check(all(d <= source.keys() for d in deps.values()), "unexpected input dependency")
    total = sum(add(path, path.read_bytes(), True) for path in sorted(HERE.glob("*.lean")))
    public = set().union(*(reports[name] for name in local))
    check((len(local), total, len(public)) == LOCAL, (len(local), total, len(public)))
    needed, order = set(), []
    while len(order) < len(source):
        ready = sorted(name for name in source.keys()-needed if deps[name] <= needed)
        check(ready, sorted(source.keys()-needed))
        order.extend(ready)
        needed.update(ready)
    reachable = set(local)
    for name in reversed(order):
        if name in reachable:
            reachable.update(deps[name])
    check(reachable == source.keys(), sorted(source.keys()-reachable))
    check(not any(HERE.glob("*.olean")), "unexpected local object")
    print(f"PASS {len(source)-len(local)} direct and transitive input modules, "
          f"{len(seen)-len(public)} input reports, {len(local)} new modules, "
          f"{total} theorems, {len(public)} new reports", flush=True)
    return source, reports, deps, local, public


def check_reports(output, module, names):
    seen = set()
    for line in re.sub(r"\n[ \t]+", " ", output.strip()).splitlines():
        match = REPORT.fullmatch(line)
        check(match, (module, line))
        name, used = match.groups()
        check(not used or set(used.split(", ")) <= ALLOWED, (module, line))
        check(name not in seen, (module, name))
        seen.add(name)
    check(seen == names, (module, seen ^ names))


def packages(project):
    pinned(project / "lean-toolchain", TOOLCHAIN)
    pkgs = json.loads(pinned(project / "lake-manifest.json", LAKE))["packages"]
    version = run(project, "lean", "--version")
    check("version 4.19.0," in version and "6caaee842e94" in version, version)
    print(version, flush=True)
    result = []
    for item in pkgs:
        p = project / ".lake" / "packages" / item["name"]
        check(run(p, "git", "rev-parse", "HEAD") == item["rev"], p)
        lib = p / ".lake" / "build" / "lib" / "lean"
        if lib.is_dir():
            check(not (lib / "XuGap").exists(), lib)
            result.append(str(lib.resolve()))
    return result


def replay(project, jobs, entries):
    source, reports, deps, local, public = entries
    libs = packages(project)
    # Each client sees the whole package. Divide the repeated audit into fixed blocks.
    for start in range(0, len(public), 40):
        name = f"PublicWardMassOrder{start:04d}"
        names = sorted(public)[start:start+40]
        check(name not in source, name)
        source[name] = ("".join(f"import XuGap.{m}\n" for m in sorted(local)) +
                        "".join(f"#print axioms {n}\n" for n in names)).encode()
        reports[name], deps[name] = set(names), local
    with tempfile.TemporaryDirectory(prefix="two-mass-order-") as temp:
        folder = Path(temp) / "XuGap"
        folder.mkdir()
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([temp, *libs]), LEAN_NUM_THREADS="1")
        for name, raw in source.items():
            (folder / (name+".lean")).write_bytes(raw)

        def job(name):
            path = folder / (name+".lean")
            options = []
            if name.startswith("ActualFilledCentered"):
                options = ["-Dlinter.unusedSectionVars=false"]
            output = run(project, "lean", "-j1", "--trust=0", *options, "-R", temp,
                         "-o", str(path.with_suffix(".olean")), str(path), env=env)
            check_reports(output, name, reports[name])

        done, running = set(), {}
        with ThreadPoolExecutor(jobs) as pool:
            while len(done) != len(source):
                ready = sorted(name for name in source.keys()-done-set(running.values())
                               if deps[name] <= done)
                for name in ready[:jobs-len(running)]:
                    running[pool.submit(job, name)] = name
                check(running, "dependency cycle")
                for task in wait(running, return_when=FIRST_COMPLETED).done:
                    task.result()
                    name = running.pop(task)
                    done.add(name)
                    print(f"{len(done)}/{len(source)} {name} {len(reports[name])} checked", flush=True)
    print(f"PASS fresh replay and {len(public)} repeated reports, standard axioms only")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", default=PROJECT, type=Path)
    parser.add_argument("--jobs", default=1, type=int)
    parser.add_argument("--git", action="store_true", help="compare input blobs with the pinned Git tree")
    parser.add_argument("--sources-only", action="store_true")
    args = parser.parse_args()
    check(1 <= args.jobs, "jobs must be positive")
    entries = inventory(args.git)
    if args.sources_only:
        return
    replay(args.project.resolve(), args.jobs, entries)


if __name__ == "__main__":
    main()
