"""Compare the specialized finite definitions to the statement at the proof input."""
from pathlib import Path
import re
import subprocess


HERE = Path(__file__).resolve().parent
BASE = "n1/research/lattice_gap_statement_20261229/LatticeGap/"
REV = "51ca705b90d8e7a432aab0b522d892d197baa7bb"


def source(path, pin):
    blob = subprocess.check_output(
        ["git", "rev-parse", REV + ":" + BASE + path], cwd=HERE
    ).decode().strip()
    if blob != pin:
        raise ValueError(path)
    return subprocess.check_output(["git", "cat-file", "blob", blob], cwd=HERE).decode()


def excerpt(text, start, stop):
    i = text.index(start)
    return text[i:text.index(stop, i + len(start))].strip()


def check(text, item):
    if text.count(item) != 1:
        raise ValueError(item)


def body(text):
    return text.partition(" :=\n")[2].strip()


def main():
    fields = source("Fields.lean", "132b8b8628ca65ee2cec4cbad214f3f9ab61d262")
    xi = source("Xi/Nodes.lean", "ae2b8880f514221644cff446be5b9f256bba11c3")
    spin = (HERE / "Spin.lean").read_text()
    subtract = (HERE / "Subtract.lean").read_text()
    check(spin, excerpt(fields, "inductive Letter", "/-- One more derivative"))
    check(spin, excerpt(fields, "/-- A factor with a color index", "def wordWeight"))
    lattice = excerpt(fields, "/-- Words in the slots", "end LatticeGap")
    check(spin, lattice.replace(
        "    (FreeAlgebra.equiv",
        "    (MonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap ∘ₗ\n    (FreeAlgebra.equiv",
    ))
    check(spin, excerpt(xi, "def plusRaw", "/-- Everything that is chosen for P"))
    smear = body(excerpt(xi, "def plusSmear", "/-- The smeared plus bilinear on A minus"))
    smear = smear.replace("X.Z i N", "Z").replace("P.tr.a N", "a")
    smear = smear.replace("f (P.tr.pos i N x)", "f x").replace("LatticeGap.polyAt", "polyAt")
    if re.sub(r"\s+", " ", smear.replace("polyAt (a)", "polyAt a")) != body(excerpt(subtract, "def plusSmear", "include ha")):
        raise ValueError(smear)
    centered = body(excerpt(xi, "def plusA ", "namespace Auxiliary"))
    centered = centered.replace("plusSmear X i N f U", "plusSmear a Z f U")
    centered = centered.replace("LatticeGap.expect (P.tr.β i N) (P.tr.m i N)", "expect β 0")
    centered = centered.replace("plusSmear X i N f", "plusSmear (n:=r.geometry.n) a Z f")
    if re.sub(r"\s+", " ", centered) != body(excerpt(subtract, "def plusA ", "theorem pair_contact")):
        raise ValueError(centered)
    print("Checked two statement blobs, field excerpts and both massless A specializations.")


if __name__ == "__main__":
    main()
