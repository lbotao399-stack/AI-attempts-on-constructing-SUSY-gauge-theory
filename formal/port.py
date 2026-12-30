#!/usr/bin/env python3
"""The Lean project is a pinned upstream proof plus the changes kept here.

  port.py assemble UPSTREAM NEW_DIRECTORY   build the project tree
  port.py save     UPSTREAM PROJECT         record the changes of a project tree

Upstream has no licence for redistribution, so its text is not copied:
  overlay/F       a file that is mostly new; `--@upstream A B` stands for lines A..B of upstream F
  edits/F.json    a file that keeps long upstream lines; each edit is [line, start, end, new text],
                  replacing the characters start..end counted from the start of that line
  unused.txt      modules that the target does not need; only their import lines are kept
A new file under a directory listed in `adapted` of upstream.json is recorded against the upstream
file of the same name in the directory given there.
To review the changes, assemble the tree and diff it against upstream.
"""
import difflib, hashlib, json, re, shutil, subprocess, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
OVERLAY, EDITS = HERE / "overlay", HERE / "edits"
PIN = json.loads((HERE / "upstream.json").read_text())


def git(root, *args):
    return subprocess.run(["git", "-c", "core.quotepath=off", "-C", root, *args], check=True, capture_output=True, text=True).stdout


def check_upstream(root):
    if git(root, "rev-parse", "HEAD").strip() != PIN["commit"] or git(root, "status", "--porcelain", "-uno"):
        sys.exit(f"upstream checkout must be a clean {PIN['commit']}")


def source(name):
    """The upstream file that `name` is recorded against."""
    for new, old in PIN["adapted"].items():
        if str(name).startswith(new):
            return Path(old + str(name)[len(new):])
    return name


UNUSED = HERE / "unused.txt"


def unused():
    return [m.strip().replace(".", "/") + ".lean" for m in UNUSED.read_text().split("\n") if m.strip()]


def imports_only(text):
    return "".join(line for line in text.splitlines(keepends=True) if line.startswith("import "))


def digest(text):
    return hashlib.sha256(text.encode()).hexdigest()


def starts(text):
    at, out = 0, [0]
    for line in text.splitlines(keepends=True):
        at += len(line)
        out.append(at)
    return out


def assemble(upstream, target):
    check_upstream(upstream)
    shutil.copytree(upstream, target, ignore=shutil.ignore_patterns(".git", ".lake"))
    for name in PIN["removed"]:
        (target / name).unlink()
    for name in unused():
        (target / name).write_text(imports_only((upstream / name).read_text()))
    for f in sorted(OVERLAY.rglob("*.lean")):
        name = f.relative_to(OVERLAY)
        base = upstream / source(name)
        old = base.read_text().splitlines(keepends=True) if base.exists() else []
        out = []
        for line in f.read_text().splitlines(keepends=True):
            m = re.fullmatch(r"--@upstream (\d+) (\d+)\n", line)
            out += old[int(m[1]) - 1:int(m[2])] if m else [line]
        (target / name).parent.mkdir(parents=True, exist_ok=True)
        (target / name).write_text("".join(out))
    for f in sorted(EDITS.rglob("*.json")):
        name, rec = f.relative_to(EDITS).with_suffix(""), json.loads(f.read_text())
        old = (upstream / source(name)).read_text()
        if digest(old) != rec["upstream"]:
            sys.exit(f"{name}: unexpected upstream text")
        at, new, pos = starts(old), [], 0
        for line, a, b, text in rec["edits"]:
            new += [old[pos:at[line - 1] + a], text]
            pos = at[line - 1] + b
        new = "".join(new) + old[pos:]
        if digest(new) != rec["result"]:
            sys.exit(f"{name}: edits do not give the recorded text")
        (target / name).parent.mkdir(parents=True, exist_ok=True)
        (target / name).write_text(new)


def token_edits(old, new):
    a, b = old.splitlines(keepends=True), new.splitlines(keepends=True)
    at = starts(old)
    for op, i, j, k, l in difflib.SequenceMatcher(None, a, b, autojunk=False).get_opcodes():
        if op == "equal":
            continue
        s, t = "".join(a[i:j]), "".join(b[k:l])
        x, y = re.findall(r"\w+|\s+|[^\w\s]", s), re.findall(r"\w+|\s+|[^\w\s]", t)
        offs = [0]
        for w in x:
            offs.append(offs[-1] + len(w))
        for op2, p, q, r, u in difflib.SequenceMatcher(None, x, y, autojunk=False).get_opcodes():
            if op2 != "equal":
                line = s[:offs[p]].count("\n") + i + 1
                base = at[i] + offs[p] - at[line - 1]
                yield [line, base, base + offs[q] - offs[p], "".join(y[r:u])]


def save(upstream, project):
    check_upstream(upstream)
    for d in (OVERLAY, EDITS):
        shutil.rmtree(d, ignore_errors=True)
    names = set(git(project, "diff", "--name-only", PIN["commit"]).split())
    names |= set(git(project, "ls-files", "--others", "--exclude-standard").split())
    names = {n for n in names if n.endswith((".lean", "lakefile.toml")) and not n.startswith(".lake/")}
    removed = sorted(n for n in names if not (project / n).exists())
    if removed != sorted(PIN["removed"]):
        sys.exit(f"update `removed` in upstream.json: {removed}")
    kept = []
    for name in sorted(names - set(removed)):
        new = (project / name).read_text()
        if (upstream / name).exists() and new == imports_only((upstream / name).read_text()):
            kept.append(name[:-5].replace("/", "."))
            continue
        base = upstream / source(name)
        old = base.read_text() if base.exists() else ""
        a, b = old.splitlines(keepends=True), new.splitlines(keepends=True)
        blocks = difflib.SequenceMatcher(None, a, b, autojunk=False).get_matching_blocks()
        out, pos = [], 0
        for m in blocks:
            if m.size >= 4:
                out += b[pos:m.b] + [f"--@upstream {m.a + 1} {m.a + m.size}\n"]
                pos = m.b + m.size
        out += b[pos:]
        copied = {line for line in a if len(line) > 60 and not line.startswith(("open ", "import "))}.intersection(out)
        if sum(m.size for m in blocks) >= 0.6 * len(b) or copied:
            dest = EDITS / (name + ".json")
            rec = {"upstream": digest(old), "result": digest(new), "edits": list(token_edits(old, new))}
            text = json.dumps(rec, ensure_ascii=False, indent=None).replace("], [", "],\n [")
        else:
            dest, text = OVERLAY / name, "".join(out)
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_text(text)
    UNUSED.write_text("".join(m + "\n" for m in kept))


if __name__ == "__main__":
    if len(sys.argv) != 4 or sys.argv[1] not in ("assemble", "save"):
        sys.exit(__doc__)
    {"assemble": assemble, "save": save}[sys.argv[1]](Path(sys.argv[2]).resolve(), Path(sys.argv[3]).resolve())
