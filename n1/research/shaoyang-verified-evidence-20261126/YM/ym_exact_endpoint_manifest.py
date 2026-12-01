"""Extract exact pinned Comparator source/endpoint identities; never invokes Lean."""
import argparse
from hashlib import sha1, sha256
import json
from pathlib import Path

from ym_endpoint_log_identity import parse_endpoint_log
from ym_replay_receipt import CONTROLS
from ym_replay_status_map import status_map

COMMIT = "b379615f559643d30b49fb2e05e1efb83d755fc8"
REQUIRED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}
COMMON = {"scripts/verify.py": "6e2b35f3b9231902ffd362c026cd074a54614a7a",
          "verification/tool-pins.json": "078122944e374cabeed324cd2111651491c4f68a"}
ENDPOINTS = {
    "submission": ("Challenge", "Solution", "YangMills.jointExistence",
                   ("dd361507433045125bef115cba83bdcdd861a8d2",
                    "bc4539058af0512ece71dc525f9bb80e79c99e72",
                    "840270835f3ef60e74d461c83631dc380a859aa4")),
    "acceptance": ("AcceptanceChallenge", "CombinedAcceptance", "YMReview.Acceptance.combined_acceptance",
                   ("0628429366125be4ea5440be6b2061ead4911a06",
                    "403c16db27cc117ec7196c3a88ae3a957c13928d",
                    "2b22d1c94ca5b21fdfaae89e97e6c05ad7096af9")),
    "ope": ("OPEChallenge", "OPECheck", "YMReview.OPE.constructed",
            ("4b6b5f92d152c2b9117ce83b3832cefca3576292",
             "bab22a2494382335aaa4a925cb914277628037ad",
             "87baa3e02f36aee7b611bac2fe940c504c01c87c")),
}
CONTROLS_CHAL = dict.fromkeys(CONTROLS, "5dc72400d6cab284a3536733240818a426a6a518")
CONTROLS_CHAL["definition_mismatch"] = "715a6dc20fe6350a08da3777b8c5155a7800ee25"
CONTROLS_SOL = {
    "accept": "e9c4c10a7207086407b83ac798549a851fb8b626",
    "definition_mismatch": "98e012907aefc3c215977681f16a60313b1a48d9",
    "forbidden_axiom": "8b1ced930640d33cae4ed9ab934005e00c429835",
    "statement_mismatch": "74f244b019c0a6cc5fe2d7c1ee08e87de8f8a82b",
}
CONTROL_CONFIG = "db9406c5ef58916e5d3858166ef9c07a4ffc62db"


def git_blob(raw):
    return sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def read_relative(root, relative):
    p = root
    for part in Path(relative).parts:
        p /= part
        if p.is_symlink():
            raise ValueError(f"symlink is not pinned evidence: {relative}")
    if not p.is_file():
        raise ValueError(f"missing pinned file: {relative}")
    return p.read_bytes()


def pin_paths(root, files):
    data = {}
    for relative, blob in files.items():
        raw = read_relative(root, relative)
        if git_blob(raw) != blob:
            raise ValueError(f"pinned Git blob mismatch: {relative}")
        data[relative] = {"git_blob": blob, "sha256": sha256(raw).hexdigest()}
    return data


def endpoint_files(name, chal, sol, pins):
    cfg = f"verification/{name}.json"
    sources = [f"submission/{x}.lean" for x in (chal, sol)] if name == "submission" else [
        f"verification/{chal}.lean", f"checks/{sol}.lean"]
    return dict(zip([cfg] + sources, pins))


def extract(package, receipt=None, inventory=None):
    package = package.resolve()
    out = {"committee_commit": COMMIT, "source_only": pin_paths(package, COMMON),
           "state": "not_passing", "endpoints": {}, "controls": {}}
    for name, (chal, sol, theorem, pins) in ENDPOINTS.items():
        files = endpoint_files(name, chal, sol, pins)
        checked = pin_paths(package, files)
        cfg = json.loads(read_relative(package, f"verification/{name}.json"))
        if (cfg["challenge_module"], cfg["solution_module"], cfg["theorem_names"]) != (chal, sol, [theorem]
        ) or set(cfg["permitted_axioms"]) != REQUIRED_AXIOMS:
            raise ValueError(f"unexpected theorem/modules/axioms in {name}")
        out["endpoints"][name] = {"theorem": theorem, "source_files": checked,
                                  "expected_log": f"comparator-{name}.log", "state": "not_evidenced"}
    for name in CONTROLS:
        prefix = f"verification/controls/{name}/"
        files = {prefix + file: blob for file, blob in (
            ("comparator.json", CONTROL_CONFIG), ("Challenge.lean", CONTROLS_CHAL[name]),
            ("Solution.lean", CONTROLS_SOL[name]), ("lakefile.toml","3158e89fe0e7c3b2f12e723c3a7243a85e410d1d"),
            ("lean-toolchain","94b9f495baff80fd9cb44aad8f4762cb3b2066fe"))}
        out["controls"][name] = {"source_files": pin_paths(package, files),
                                 "expected_log": f"control-{name}.log", "state": "not_evidenced"}
    if receipt is not None:
        m = status_map(receipt, inventory)
        out["receipt"] = m
        if m["final_replay"] == "bound_structural_match_only":
            root = receipt.resolve().parent
            for n, stage in out["endpoints"].items():
                chal, sol, theorem, _ = ENDPOINTS[n]
                log = read_relative(root, stage["expected_log"])
                digest = m["gates"][f"comparator_{n}"]["logs_sha256"][stage["expected_log"]]
                if sha256(log).hexdigest() != digest:
                    raise ValueError("endpoint log changed after receipt verification")
                try:
                    identity = parse_endpoint_log(log.decode("utf-8"), chal, sol, theorem,
                        allowed_axioms=REQUIRED_AXIOMS,
                        other_theorems={d[2] for k, d in ENDPOINTS.items() if k != n})
                except ValueError as exc:
                    raise ValueError(f"{stage['expected_log']}: {exc}") from exc
                stage.update(state="bound_structural_match", log_sha256=digest, transcript_identity=identity)
            for stage in out["controls"].values():
                stage.update(state="bound_structural_match", log_sha256=m["gates"]["controls"]["logs_sha256"][stage["expected_log"]])
            out["state"] = "bound_structural_match_only"
    return out


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("committee_package", type=Path, help="checkout subdir submissions/openai-20261028")
    p.add_argument("--receipt", type=Path)
    p.add_argument("--owner-inventory", type=Path)
    a = p.parse_args()
    try:
        result = extract(a.committee_package, a.receipt,
                         json.loads(a.owner_inventory.read_text()) if a.owner_inventory else None)
    except (ValueError, KeyError, OSError, TypeError) as e:
        p.exit(1, f"REJECT: {e}\n")
    print(json.dumps(result, indent=2))
    raise SystemExit(0 if result["state"] == "bound_structural_match_only" else 2)
