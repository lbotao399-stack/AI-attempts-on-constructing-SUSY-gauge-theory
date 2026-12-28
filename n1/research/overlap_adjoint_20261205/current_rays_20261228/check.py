"""Check frozen algebra evidence, optionally replay all computations."""
import argparse
import ast
from hashlib import sha1, sha256
import os
from pathlib import Path
import subprocess
import sys


HERE = Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("assertions required")


def read(name):
    return (HERE/name).read_text().splitlines()


def inputs():
    t = (HERE.parent/"reduced_differential_20261228"/"First.md").read_bytes()
    assert sha1(b"blob "+str(len(t)).encode()+b"\0"+t).hexdigest() == (
        "7e2782608c928f42c08c2967ecef9a8501b63f94")
    u = (HERE.parent/"reduced_differential_20261228"/"Product.md").read_bytes()
    assert sha1(b"blob "+str(len(u)).encode()+b"\0"+u).hexdigest() == (
        "c149eb433c5be3426445a436f9a94a9a0183cce2")
    checked = set()
    for line in read("FILES.sha256"):
        digest, name = line.split("  ")
        assert Path(name).name == name and name not in checked
        assert sha256((HERE/name).read_bytes()).hexdigest() == digest, name
        checked.add(name)
    assert len(checked) == 63
    runs = [row.split("\t") for row in read("runs.tsv")[1:]]
    assert len(runs) == len({r[2] for r in runs}) == 24
    assert {p for p in checked if p.endswith(".txt")} == {r[2] for r in runs}
    assert {p for p in checked if p.endswith(".py")} == {r[0] for r in runs} | {"check.py"}
    print(f"First and Product pins, {len(checked)} file digests, {len(runs)} source/output assignments OK")
    return runs


def test(runs):
    a = read("ray_count.txt")
    counts = [tuple(map(int,r.split()[7:10])) for r in a[:3]]
    assert counts == [(14288,2247,58), (30340,1485,0), (14171,46,0)]
    for i, expected in [(0,[9,6,3,1,1]),(2,[37,24,11,3,1])]:
        assert ast.literal_eval(read("ray_colors.txt")[i].split("kernel ")[1]) == expected
    v = read("ray_ten_one.txt")
    assert sum(int(w.split()[-1]) for w in v if w.startswith("column ")) == 1485
    assert sorted(int(w.split()[1]) for w in v if w.startswith("remove ")) == [
        i for i in range(32) if i not in (9,10,11,15)]
    assert [int(w.split("needed ")[1].split()[0]) for w in v
            if w.startswith("block ")] == [15,11,11,9,10]
    assert v[-1] == "PASS conditional on the three local odd-spin tests"
    packed = read("ray_local_packed.txt")
    sparse = [row for p,_,f in runs if p=="ray_local_spin.py" for row in read(f)]
    assert packed[0]=="lane control PASS" and len(packed)==9
    assert sorted(packed[1:]) == sorted(sparse)
    for row in sparse:
        x,y,r,w,n,_,i,j,_,g = row.split()[5:]
        assert int(n)==int(i)+int(j) and r=="6" and g=="0"
        assert "|"+"|".join([x+","+y,w,n,i,j])+"|" in read("TEN-ONE.md")
    upper = 2247-1971-58
    w = read("wedge.txt")
    assert w[0]=="wedge characteristic 65521"
    assert w[1].endswith("read 376 pivots 58") and w[3].endswith("read 10451 pivots 1971")
    assert w[-3:]==["joint rational inverses 4952",f"cohomology upper {upper}","PASS"]
    for p in (1009,1013):
        lines = read(f"ray_certificate-{p}.txt")
        assert lines[2]=="length 11 domain 58 lower 58 kernel upper 0"
        assert lines[5:]==["length 10 domain 2247 lower 1971 kernel upper 276",
                          f"central upper {upper}"]
        assert read(f"ray_axis_cert-{p}.txt")==[
            f"prime {p} axis 14 14 10 monomials 358 samples 218 rank {upper}"]
    assert read("ray_axis.txt")[:2]==["xy,r 14 14 10 axis 358",f"products lower {upper}"]
    spin = read("spin.txt")
    m = []
    for j,line in enumerate(spin[:9]):
        degree,dim,lower,products,rank,copies = map(int,line.split()[1::2])
        assert degree==j and copies==rank-lower and rank<=dim
        assert "|"+line.split()[1]+"|"+"|".join(line.split()[3::2])+"|" in read("Character.md")
        m.append(copies)
    assert m==[11,32,41,46,38,27,15,6,2] and sum(m)==upper
    assert sum(v*(2*j+1) for j,v in enumerate(m))==1592
    two = read("minimum.txt")
    assert two[2].endswith(" 288") and two[-1]=="PASS"
    assert [int(r.split()[-1]) for r in two if r.startswith("after")] == [46,30,14,4,2,1]
    print("length 10 central",upper+1,"singlets",m[0],"total",1592+5)
    print("length 11 zero, local checks OK")
    r = read("rows.txt")
    rows = [list(map(int,line.split())) for line in r[1:-2]]
    assert [line[0] for line in rows] == list(range(1,11))
    assert all(line[1] == 2**(line[0]+1)-1 for line in rows)
    assert [sum(line) for line in zip(*rows)][1:] == [4082,103157,1349014,583718,9236]
    assert r[-1]=="PASS"
    assert read("harmonics.txt")[-2:] == [
        "primes 1009 65521 exact sequences 60 total middle dimension 13010","PASS"]
    assert read("pencil.txt")[-3:] == [
        "rational ranks 154 pivots 16354 off diagonal 25843",
        "broken endpoint control 5 of 6","PASS"]
    m = read("minimum_check.txt")
    table = [list(map(int,line.split())) for line in m[1:10]]
    assert [row[0] for row in table] == list(range(1,10))
    assert [row[5] for row in table] == [0,0,0,3,0,4,5,4,1]
    assert [row[6] for row in table] == [2,0,3,0,0,0,0,0,0]
    assert all(row[3]-row[5]-row[6] == row[7] == int(row[0] in (2,5,7))
               for row in table)
    assert m[10:] == ["seven -36 -12","nine 36 -144 180","PASS"]
    top = read("top.txt")
    assert top[:2] == ["closed quadratic expressions 55 lower 2 seven -6 nine 18",
                       "lost triangularity 40"]
    assert sum(int(row.split()[7]) for row in top[2:-2]) == 29416
    assert top[-2:] == ["total pivots 29416","PASS"]
    assert read("shears.txt") == [
        "Cartan and square 7280 wrong curl factor failures 3640",
        "color replacements 720 ungraded failures 125",
        "orders 0..64 scalar 2144 one-form 4290",
        "omitted cotangent term at order zero 0 of 2","PASS"]
    assert read("ratios.txt") == [
        "layers 0..32 scalar 6732 curl 67320 gradient 35640",
        "paired scalar ranks through 64 OK",
        "exceptional linear one-form at 5/2 detected",
        "target costs strictly beyond constant monomials 170482","PASS"]
    rows = read("excess.txt")
    data = [l.split() for l in rows[:-2]]
    assert [int(v[0]) for v in data] == list(range(15))
    assert all(len(v)==9 and v[5]=="lower" and v[7]=="sign" for v in data)
    assert sum(sum(map(int,v[1:5])) for v in data) == 19676
    assert sum(int(v[6]) for v in data) == 80778
    assert sum(int(v[8]) for v in data) == 1557
    assert rows[-2:]==["pivots lower ungraded 19676 80778 1557","PASS"]
    assert read("cubic.txt")==[
        "signed cofactor comparisons and unsigned errors 19964 354",
        "pairs exceptional opposite 661650 9801 4852",
        "triangular lifts and larger terms 2558 16463",
        "singular false pivot caught 14","PASS"]
    print("order, Cartesian relations, sampling, Hamiltonian, shear, lift and equality checks OK")


def replay(runs):
    for script,args,out in runs:
        cmd = [sys.executable,"-I","-B","-W","error",script]
        if args!="-":
            cmd.extend(args.split())
        env = dict(os.environ,OPENBLAS_NUM_THREADS="1",OMP_NUM_THREADS="1",MKL_NUM_THREADS="1")
        result = subprocess.run(cmd, cwd=HERE, env=env, check=True, capture_output=True)
        assert not result.stderr and result.stdout==(HERE/out).read_bytes(), out
        print(out,"reproduced",flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay",action="store_true")
    args = parser.parse_args()
    records = inputs()
    test(records)
    if args.replay:
        replay(records)
