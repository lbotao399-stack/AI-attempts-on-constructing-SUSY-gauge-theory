"""Export the local SU(3) submission, the ledger and all direct repository inputs."""
import argparse
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
import audit
import review
import score


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT, text=True).strip()


def export(tree, destination):
    paths, local, inputs, remote = audit.inventory()
    audit.bindings(paths, local, False)
    stored = (ROOT / "proofs" / audit.SOURCE).read_text()
    score.require(stored == audit.register(inputs, remote, audit.tree(), tree),
                  "the source register differs from the supplied Git snapshot")
    score.require(not git("status", "--porcelain", "--", "."), "commit local SU(3) changes first")
    head = git("rev-parse", "HEAD")
    files = {p: (tree / p).read_bytes() for p in inputs}
    baseline = "n1/milestones/ledger.json"
    files[baseline] = (ROOT.parents[1] / baseline).read_bytes()
    own = ("README.md", "REVIEW.zh.md", "INDEPENDENT_CROSS_AUDIT.zh.md", "CONTRACT.md", "migration.tsv",
           "decisions.json", "submissions.json", "audit.py", "review.py", "score.py", "snapshot.py", "verify.py")
    members = list(own) + ["proofs/" + key for key in paths | {audit.SOURCE}]
    members += ["checks/" + p.name for p in (ROOT / "checks").glob("*.py")]
    members += ["reviews/" + entry["file"] for entry in score.load("decisions.json").values()]
    for rel in sorted(set(members)):
        path = ROOT / rel
        score.require(not path.is_symlink() and path.resolve().is_relative_to(ROOT), rel)
        content = path.read_bytes()
        score.require(git("hash-object", str(path)) == git("rev-parse", "HEAD:./" + rel),
                      "uncommitted evidence " + rel)
        files["n1/su3/" + rel] = content
    files["n1/su3/review.html"] = review.make_page().encode("utf-8")
    files["START.txt"] = (
        "SU(3) N=1 SYM\n\nOpen n1/su3/review.html after extraction.\n"
        "先读 n1/su3/REVIEW.zh.md，再用同目录下的 review.html 逐项核对。\n"
        "Read n1/su3/README.md and n1/su3/proofs/join.md for the scope of the submissions.\n"
        "The review status is in the index and can be recomputed offline.\n\n"
        "cd n1/su3\npython3 -IB score.py --baseline\npython3 -IB score.py\n"
        "python3 -IB audit.py --tree ../..\n\n"
        "All directly cited repository inputs (including the self-contained UV supplier proofs) are bundled; zero external manuscripts are required.\n"
        f"Source snapshot  {audit.BASE}\nLocal submission  {head}\n"
    ).encode("utf-8")
    files["SHA256SUMS"] = "".join(f"{sha256(b).hexdigest()}  {p}\n"
                                   for p, b in sorted(files.items())).encode("utf-8")
    with ZipFile(destination, "x") as archive:
        for p, data in sorted(files.items()):
            archive.writestr(ZipInfo(p), data, compress_type=ZIP_DEFLATED, compresslevel=9)
    print(head, len(files), "files")
    print(score.digest(destination), destination)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tree", type=Path, help="source checkout containing n1 at the baseline")
    parser.add_argument("archive", type=Path, help="new ZIP file, outside the SU(3) source folder")
    args = parser.parse_args()
    export(args.tree, args.archive)
