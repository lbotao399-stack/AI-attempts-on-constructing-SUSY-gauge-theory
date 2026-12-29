"""Check current conservation and the two reduced conditional gap implications."""
import argparse
from pathlib import Path
import re
import runpy
import tempfile
from hashlib import sha256

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE.parent / "lean_h1_physical_threshold_20261230" / "threshold.py"
PREVIOUS_SHA = "f13fb5005261feb52d48697c6ac068dfaa2e894cb6bb3214f5950d852fa730af"
STRESS = HERE.parent / "overlap_stress_translation_20261230"
CHECK = "aee536da4b30853fdf2a954b91aa9447baef61f25ab4216a3585533036e8842f"
PINS = "5db0d77a523b0fc051503e32b53f0a676907d1566d8f71e9e98dd4ee5eabbf19"
LIST = "175986ea552712aa885f086a7aec75d0c974a2dc14b528b48b1e4420bcdcf4c4"
CLAIMS = {
    "BalanceData": "cba028fe72da9cd1bd1b9d8c73f5274ea2310a193e91ee7bfd877225baa67c39",
    "BalanceAdditional": "66937ae540d072ccb24911ba434d0642ce8fcce7e01325a29e80d36f7887ebfc",
    "BalanceClaim": "b45263f00e260c894e6e59a74996683894f1007baae16466018c59f072ceb0fb",
    "ReducedClaim": "a9086feb5290ec066e32e6e913301059024fadaf27f1abc929dfcc7ccaa81475",
    "BalanceSharp": "68a047162ecbab7c1c406ff02ae53460d8ff111b6014098952e79c0e7a651562",
}


def compare_fields(texts, require):
    """Match the 40 retained fields outside Seed and the entire sharp conclusion."""
    def fields(name, mod, stop):
        s = texts[mod].decode().split(f"structure {name} (T : Theory) : Prop where\n")[1]
        body = re.sub(r"/-.*?-/", "", s.split(stop)[0], flags=re.S)
        rows = [part.strip() for part in re.split(r"\n(?=  \S)", body) if part.strip()]
        types = {r.split()[0]: " ".join(r.split()) for r in rows}
        require(len(types) == len(rows), "repeated field")
        return types

    rest = fields("Rest", "StressRest", "theorem assemble")
    data = fields("Data", "BalanceData", "#print")
    additional = fields("Additional", "BalanceAdditional", "#print")
    missing = {"J_dim", "Θ_dim", "Θ_conserved"}
    require((len(data), len(additional)) == (11, 29), "balance field counts")
    require(not data.keys() & additional.keys(), "overlapping fields")
    require(data | additional == {n: t for n, t in rest.items() if n not in missing},
            "the retained field types differ from the originals")
    before = texts["TheoryClaim"].decode().split("def Sharp : Prop :=")[1].split("#print")[0]
    after = texts["BalanceSharp"].decode().split("def ReducedSharp : Prop :=")[1].split("#print")[0]
    wanted = before.replace("∀ T : Theory, SYM T →",
                            "∀ {T : Theory}, Seed T → Data T → Additional T → OneWard T →")
    require(after == wanted and before != wanted, "threshold conclusion")


def sources(prev, api):
    check, require = prev["checked"], prev["require"]
    api["STATEMENT"]["TheoryClaim"] = prev["CLAIM"]
    texts, deps, old = prev["sources"](api)
    require(len(texts) == 2155 and len(old) == 45, "threshold closure")
    check(STRESS / "translate.py", CHECK)
    for row in check(STRESS / "SHA256SUMS", PINS).decode().splitlines():
        h, name = row.split("  ")
        require(Path(name).name == name, name)
        check(STRESS / name, h)
    stress = runpy.run_path(str(STRESS / "translate.py"))
    st, sd, earlier = stress["sources"](api)
    require(len(st) == 32 and len(earlier) == 88, "stress closure")
    for n in texts.keys() & st.keys():
        require(texts[n] == st[n] and deps[n] == sd[n], n)
    texts.update(st)
    deps.update(sd)
    for n in ["StressClaim", "OneClaim"]:
        api["STATEMENT"][n] = prev["digest"](texts[n])

    rows = check(HERE / "declarations.tsv", LIST).decode().splitlines()
    require(rows.pop(0) == "module\tkind\tdeclaration", "declaration header")
    targets = {}
    for r in rows:
        m, kind, n = r.split("\t")
        require(re.fullmatch("[A-Za-z]+", m) and kind in {"def", "theorem", "structure"}, r)
        require(re.fullmatch(r"CurrentBalance\.[\w.]+", n) and n not in targets, r)
        targets[n] = (m, kind)
    local = {m for m, _ in targets.values()}
    require(local == {f.stem for f in HERE.glob("*.lean")}, "source set")
    require(len(local) == 28 and len(targets) == 55 and local.isdisjoint(texts), "new roots")
    for n in sorted(local):
        data = (HERE / prev["path_of"](n)).read_bytes()
        imports, body = api["header"](api["code"](n, data.decode()))
        require(not api["BANNED"].search(body), n)
        require(not re.search(r"@\[|\battribute\b|\bset_option\b", body), n)
        prints = re.findall(r"(?m)^#print axioms (\S+)$", body)
        require(prints == [k for k, (m, _) in targets.items() if m == n], n)
        texts[n] = data
        deps[n] = [m for m in imports if m.split(".")[0] not in api["EXTERNAL"]]
    reachable, todo = set(), ["BalanceEnd"]
    while todo:
        m = todo.pop()
        if m not in reachable:
            reachable.add(m)
            todo.extend(deps[m])
    require(reachable == texts.keys() and len(texts) == 2213, f"full import closure {texts.keys() - reachable}")
    for n, h in CLAIMS.items():
        require(prev["digest"](texts[n]) == h, n)
        api["STATEMENT"][n] = h
    compare_fields(texts, require)
    return texts, deps, old | earlier | targets


def client(prev, api, wanted):
    """Keep both original tests. Check the new propositions with the same objects."""
    s = prev["client"](api, {}).decode()

    def patch(old, new):
        nonlocal s
        prev["require"](s.count(old) == 1, old)
        s = s.replace(old, new)

    tick = chr(96)
    patch("def entry := " + tick + "TheoryConclusion", "def entry := " + tick + "BalanceEnd")
    modules = ", ".join(tick + name for name in api["STATEMENT"])
    patch("def statementModules := [" + tick + "TheoryClaim, " + tick + "GoT.Defs, " + tick + "GoT.Stmt.Root]",
          f"def statementModules := [{modules}]")
    identities = {
        "LocalStress.stress_from_one": "LocalStress.PlateauClaim",
        "CurrentBalance.derive": "CurrentBalance.Consequences",
        "CurrentBalance.restore_all": "CurrentBalance.Supply",
        "CurrentBalance.gap": "CurrentBalance.ReducedGap",
        "CurrentBalance.sharp": "CurrentBalance.ReducedSharp",
    }
    claims = ", ".join(tick + name for name in identities.values())
    patch("closure s.info [" + tick + "GoT.Physical.Sharp, statement]",
          f"closure s.info [{claims}, {tick}GoT.Physical.Sharp, statement]")
    kinds = {"theorem": 0, "abbrev": 1, "def": 1, "inductive": 2, "structure": 2}
    rows = ",\n    ".join(f"({tick}{n}, {tick}{m}, {kinds[k]})" for n, (m, k) in wanted.items())
    checks = """  let wanted : List (Name × Name × Nat) := [
    """ + rows + """]
  for (n, m, k) in wanted do
    let some d := s.info[n]? | refuse s!"missing {n}"
    unless s.origin[n]? == some m do refuse s!"owner of {n}"
    let ok := if k == 0 then d.isTheorem else if k == 1 then d.isDefinition else
      match d with
      | .inductInfo _ => true
      | _ => false
    unless ok do refuse s!"kind of {n}"
"""
    for name, tp in identities.items():
        checks += f"""  let some th := s.info[{tick}{name}]? | refuse "missing {name}"
  unless th.levelParams.isEmpty && th.type == mkConst {tick}{tp} do refuse "wrong type of {name}"
"""
    begin = s.index("  let wanted : List (Name × Name × Bool)")
    end = s.index("  let some result := ", begin)
    s = s[:begin] + checks + s[end:]
    patch("including GoT.Physical.sharp : GoT.Physical.Sharp",
          "including the original and reduced sharp thresholds, current conservation and restoration")
    return s.encode()


def prepare():
    if sha256(PREVIOUS.read_bytes()).hexdigest() != PREVIOUS_SHA:
        raise ValueError("changed threshold verifier")
    prev = runpy.run_path(str(PREVIOUS))
    for row in (HERE / "SHA256SUMS").read_text().splitlines():
        sha, name = row.split("  ")
        prev["require"](Path(name).name == name, name)
        prev["checked"](HERE / name, sha)
    script = prev["GOT"] / "verify.py"
    prev["checked"](script, prev["SCRIPT"])
    api = runpy.run_path(str(script))
    prev["checked"](api["PROJECT"] / "lake-manifest.json", prev["MANIFEST"])
    texts, deps, targets = sources(prev, api)
    driver = client(prev, api, targets)
    print(f"source closure {len(texts)}, declarations {len(targets)}, kernel client {prev['digest'](driver)}",
          flush=True)
    return prev, api, texts, deps, driver


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default="lean")
    parser.add_argument("--library", type=Path, action="append", default=[])
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--sources-only", action="store_true")
    parser.add_argument("--replay-only", type=Path, help="check supplied objects and recompile the statement files apart")
    args = parser.parse_args()
    prev, api, texts, deps, driver = prepare()
    require, path_of = prev["require"], prev["path_of"]
    require(args.jobs >= 1, "positive worker count required")
    if args.sources_only:
        return
    lean, libs = api["compiler"](args.lean), api["libraries"](args.library)
    for lib in libs:
        for m in texts:
            require(not (lib / path_of(m).with_suffix(".olean")).exists(), f"shadow {m}")
    with tempfile.TemporaryDirectory() as scratch:
        stage = Path(scratch)
        if args.replay_only:
            stage = args.replay_only.resolve()
            for m, data in texts.items():
                path = stage / path_of(m)
                require(path.read_bytes() == data and path.with_suffix(".olean").is_file(), m)
            print("Supplied proof objects. This option does not claim a fresh build.", flush=True)
        else:
            api["compile_all"](lean, libs, stage, texts, deps, args.jobs)
        api["replay"](lean, libs, stage, texts, driver)
    print("PASS. Ten statement modules rebuilt apart. Conditional on the retained fields and OneWard.")


if __name__ == "__main__":
    main()
