"""Rebuild the proof of GapOfTheory from source and check it.  Python >= 3.9, Lean 4.19.0.

Run from anywhere in a checkout whose Lake dependencies of n1/research/mass_gap_formal_20261227 are built:

    python3 n1/research/gap_of_theory_20261227/verify.py --jobs 8

1. It copies every project source that GapOfTheory.lean needs (this directory, and the upstream modules pinned in sources.json
   of the native point-transfer supplement) to a new empty directory and compiles each with `--trust=0`.
2. It compiles the two statement files once more, after everything else and in a directory of their own.
3. Replay.lean reads the compiled files as data and sends the theorem and all constants below it through the kernel again,
   from an empty environment. It checks the type, the axioms, and where the statement comes from.
Step 3 is what the result rests on. The checks of the source text are a second line.
"""
import argparse, concurrent.futures as futures, hashlib, json, os, re, subprocess, tempfile, time
from graphlib import TopologicalSorter
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PROJECT = HERE.parent / "mass_gap_formal_20261227"
LOCK = HERE.parent / "mass_gap_h1_native_point_transfer_20261228" / "sources.json"
LOCK_SHA = "174b0e0150d2372ae8469916d970af0264084ab40f5a1b5087694b0c08d6d4cf"
STATEMENT = {"GoT.Defs": "d2638ef024f250ff79caca7730c4ebfb537a1ebbeca669d30977ea5e45cb9465", "GoT.Stmt.Root": "c81ffbce9e56bb094aaafa7ea72a625be9564cdaa58fa501eee2ad3e5ac5c079"}
REPLAY_SHA = "3308f5939df3add0b4bc408e6719f9056d9385948560408fb86aaa7d5a433ad9"
ENTRY = "GapOfTheory"
OURS = ("GoT", "WardDag", "WardLib", "WardProof", ENTRY)
EXTERNAL = ("Mathlib", "Lean", "Init", "Std", "Batteries", "Aesop", "Qq")
BANNED = re.compile(r"\b(sorry|sorryAx|admit|axiom|unsafe|partial|native_decide|opaque|extern|implemented_by|csimp|initialize|"
                    r"prelude|import|builtin_\w+|ofReduceBool|ofReduceNat|reduceBool|reduceNat|run_tac|run_cmd|run_meta|by_elab|"
                    r"elab|elab_rules|\w+_elab|macro|macro_rules|syntax|declare_syntax_cat|simproc|dsimproc|unif_hint|notation|"
                    r"notation3|infix|infixl|infixr|prefix|postfix|binder_predicate)\b|\bdebug\b|#(?!print axioms\b)[a-z]\w*")
# No other attribute or option may occur here; so none that registers code (command_elab, term_elab, macro, tactic, init).
ATTRIBUTES = {"simp", "simps", "fun_prop", "instance"}
OPTIONS = {"maxHeartbeats", "synthInstance.maxHeartbeats", "linter.unusedSectionVars", "linter.unusedVariables"}
# The one file here with notations and string literals. It is pinned, not scanned; it copies names of newer Mathlib.
PINNED_HERE = {"GoT.Compat": "74ce41a524e5f6137c6ebd1e91eb06ecf84cbd087fb05174d6850076a076e4a8"}


def ensure(ok, message):
    if not ok:
        raise SystemExit("FAIL " + message)


def code(name, text):
    """The text without comments. Strings, quoted names, and comment marks not preceded by a space or a new line are refused:
    in `False \\/-1` or `<--` Lean reads an operator where a simple scanner sees a comment."""
    ensure("/-/" not in text and "/--/" not in text and "/-!/" not in text and "\r" not in text, f"ambiguous comment in {name}")
    out, i, depth = [], 0, 0
    while i < len(text):
        two = text[i:i + 2]
        if two == "/-" or (two == "--" and not depth):
            ensure(depth or i == 0 or text[i - 1] in " \n", f"comment mark after another character in {name}")
        if two == "/-":
            depth, i = depth + 1, i + 2
        elif two == "-/" and depth:
            depth, i = depth - 1, i + 2
            out.append(" ")
        elif depth:
            i += 1
        elif two == "--":
            i = text.find("\n", i) if "\n" in text[i:] else len(text)
        else:
            ensure(text[i] not in '"\u00ab', f"string or quoted name in {name}")
            out.append(text[i])
            i += 1
    ensure(depth == 0, f"open comment in {name}")
    return "".join(out)


def header(plain):
    """The imported names, wherever the lines break, and the rest of the text."""
    names, words = [], re.compile(r"\s*import\s+(\S+)(?=\s|$)")
    at = 0
    while m := words.match(plain, at):
        names.append(m.group(1))
        at = m.end()
    return names, plain[at:]


def scan(name, text):
    """Refuse everything unusual in a file of ours; return its imports."""
    names, rest = header(code(name, text))
    for m in names:
        ensure(m.split(".")[0] in (*OURS, "Mathlib", "D4Bridge", "XuGap"), f"import {m} in {name}")
    found = BANNED.search(rest)
    ensure(not found, f"unexpected token {found and found.group()} in {name}")
    lists = re.findall(r"(?:@\[|\battribute\s*\[)([^\[\]]*)\]", rest)
    ensure(len(lists) == rest.count("@[") + len(re.findall(r"\battribute\b", rest)), f"unreadable attribute in {name}")
    bad = {x.strip() for y in lists for x in y.split(",")} - ATTRIBUTES
    ensure(not bad, f"attribute {bad} in {name}")
    bad = set(re.findall(r"\bset_option\s+(\S+)", rest)) - OPTIONS
    ensure(not bad, f"option {bad} in {name}")
    return names


def sources():
    """Module name -> text, for all project modules the entry needs. Every upstream file must match its pinned hash."""
    lock = LOCK.read_bytes()
    ensure(hashlib.sha256(lock).hexdigest() == LOCK_SHA, "unexpected upstream source lock")
    pinned, texts, deps, todo = json.loads(lock), {}, {}, [ENTRY]
    while todo:
        name = todo.pop()
        if name in texts:
            continue
        ours = name.split(".")[0] in OURS
        ensure(ours or name in pinned, f"unknown module {name}")
        path = HERE.joinpath(*name.split(".")).with_suffix(".lean") if ours else ROOT / pinned[name]["path"]
        data = path.read_bytes()
        sha = hashlib.sha256(data).hexdigest()
        want = {**STATEMENT, **PINNED_HERE}.get(name) if ours else pinned[name]["sha256"]
        ensure(want in (None, sha), f"source mismatch for {name}")
        if ours and name not in PINNED_HERE:
            names = scan(name, data.decode())
        else:  # the hash fixes the text
            names = header(re.sub(r"/-.*?-/|--[^\n]*", " ", data.decode(), flags=re.S))[0]
        texts[name] = data
        deps[name] = [m for m in names if m.split(".")[0] not in EXTERNAL]
        todo += deps[name]
    for name in STATEMENT:
        ensure(name in texts, f"the statement file {name} is not imported")
    return texts, deps


def run(args, cwd, env=None):
    p = subprocess.run(args, cwd=cwd, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    return p.returncode, p.stdout.strip()


def compiler(lean):
    """The absolute path of the compiler. An elan proxy is resolved by the toolchain file of the formal project."""
    code, prefix = run([lean, "--print-prefix"], PROJECT)
    ensure(code == 0, prefix)
    path = Path(prefix) / "bin" / "lean"
    code, version = run([path, "--version"], HERE)
    ensure(code == 0 and "version 4.19.0," in version, version)
    print(version, flush=True)
    return path


def libraries(given):
    if not given:
        for pkg in json.loads((PROJECT / "lake-manifest.json").read_bytes())["packages"]:
            directory = PROJECT / ".lake/packages" / pkg["name"]
            ensure(run(["git", "rev-parse", "HEAD"], directory) == (0, pkg["rev"]), f"package mismatch for {pkg['name']}")
            given.append(directory / ".lake/build/lib/lean")
    given = [p.resolve() for p in given if p.is_dir()]
    ensure(any((p / "Mathlib.olean").exists() for p in given), "no built Mathlib found")
    for p in given:
        for top in (*OURS, "XuGap", "LocalBounds", "D4Bridge", "MassGapBootstrap", "ChiralRootDescent"):
            ensure(not (p / top).exists() and not (p / (top + ".olean")).exists(), f"project objects in a library: {top}")
    return given


def compile_all(lean, libs, stage, texts, deps, jobs):
    """Sources, objects and one log per module go to `stage`. Returns the number of modules."""
    for name, data in texts.items():
        dst = stage.joinpath(*name.split(".")).with_suffix(".lean")
        dst.parent.mkdir(parents=True, exist_ok=True)
        dst.write_bytes(data)
    (stage / "reports").mkdir()
    env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN")}
    env.update(LEAN_PATH=os.pathsep.join(map(str, [stage, *libs])), LEAN_NUM_THREADS="1")

    def build(name):
        src = Path(*name.split(".")).with_suffix(".lean")
        code, out = run([lean, "-j1", "--trust=0", "-o", src.with_suffix(".olean"), src], stage, env)
        (stage / "reports" / (name + ".log")).write_text(out + "\n")
        if code or "declaration uses 'sorry'" in out:
            raise RuntimeError(f"{name}\n{out[-3000:]}")

    graph, tasks, done = TopologicalSorter(deps), {}, 0
    graph.prepare()
    with futures.ThreadPoolExecutor(jobs) as pool:
        while graph.is_active():
            for name in graph.get_ready():
                tasks[pool.submit(build, name)] = name
            for task in futures.wait(tasks, return_when=futures.FIRST_COMPLETED)[0]:
                name = tasks.pop(task)
                if task.exception():
                    for t in tasks:
                        t.cancel()
                    raise SystemExit(f"FAIL {task.exception()}")
                graph.done(name)
                done += 1
                if done % 100 == 0 or name.split(".")[0] in OURS:
                    print(done, name, flush=True)
    return done


def replay(lean, libs, stage, texts, program):
    """The final step. It trusts nothing in `stage`: the objects there are input that the kernel checks again."""
    with tempfile.TemporaryDirectory() as fresh:
        fresh = Path(fresh)
        apart = fresh / "statement"
        env = {k: v for k, v in os.environ.items() if not k.startswith("LEAN")}
        for name in STATEMENT:  # GoT.Defs first, GoT.Stmt.Root imports it
            src = Path(*name.split(".")).with_suffix(".lean")
            (apart / src).parent.mkdir(parents=True, exist_ok=True)
            (apart / src).write_bytes(texts[name])
            code, out = run([lean, "-j1", "--trust=0", "-o", src.with_suffix(".olean"), src], apart,
                            {**env, "LEAN_PATH": os.pathsep.join(map(str, [apart, *libs]))})
            ensure(code == 0, f"statement file {name}: {out[-3000:]}")
            ensure((apart / src).with_suffix(".olean").read_bytes() == (stage / src).with_suffix(".olean").read_bytes(),
                   f"the object of {name} differs from a second compilation")
        print("The two statement files, compiled again apart, give the same objects. Replay: about 15 minutes, 8 GB of memory.", flush=True)
        (fresh / "Replay.lean").write_bytes(program)
        (fresh / "modules.txt").write_text("".join(name + "\n" for name in texts))
        code, out = run([lean, "--run", "Replay.lean", stage, apart, "modules.txt", lean.parents[1] / "lib/lean", *libs], fresh,
                        {**env, "LEAN_ABORT_ON_PANIC": "1"})
        print(out)
        ensure(code == 0 and "\nreplay: the kernel accepts GoT.gapOfTheory : GoT.Stmt.Root; axioms " in out, "replay")


def main():
    a = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    a.add_argument("--jobs", type=int, default=4)
    a.add_argument("--lean", default="lean", help="Lean 4.19.0 executable")
    a.add_argument("--library", action="append", type=Path, default=[],
                   help="build/lib/lean directory of a dependency, repeated; default: the Lake packages of the formal project")
    a.add_argument("--out", type=Path, help="keep sources, objects and reports in this new directory")
    a.add_argument("--replay-only", type=Path, metavar="DIR", help="compile only the statement; replay the objects in DIR, an earlier --out")
    a.add_argument("--sources-only", action="store_true", help="check hashes, imports and tokens; compile nothing")
    a = a.parse_args()
    start = time.monotonic()
    program = (HERE / "Replay.lean").read_bytes()
    ensure(hashlib.sha256(program).hexdigest() == REPLAY_SHA, "unexpected Replay.lean")
    texts, deps = sources()
    own = sum(m.split(".")[0] in OURS for m in texts)
    print(f"Sources verified: {own} modules here, {len(texts) - own} pinned upstream modules.", flush=True)
    if a.sources_only:
        return
    lean, libs = compiler(a.lean), libraries(a.library)
    if a.replay_only:
        replay(lean, libs, a.replay_only.resolve(), texts, program)
        print("PASS GoT.gapOfTheory : GoT.Stmt.Root, no hypothesis; standard axioms only. Objects were given, not compiled now.")
    else:
        with tempfile.TemporaryDirectory() as scratch:
            stage = Path(scratch)
            if a.out:
                stage = a.out.resolve()
                stage.mkdir()
            done = compile_all(lean, libs, stage, texts, deps, a.jobs)
            replay(lean, libs, stage, texts, program)
        print(f"PASS {done} modules compiled from source; GoT.gapOfTheory : GoT.Stmt.Root, no hypothesis; standard axioms only.")
    print(f"Elapsed {time.monotonic() - start:.0f}s")


if __name__ == "__main__":
    main()
