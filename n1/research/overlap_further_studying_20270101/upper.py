"""Full-colour rank bound in the exceptional high ghost sectors."""
from functools import lru_cache
from pathlib import Path
from hashlib import sha256
import argparse
import os
import subprocess
import tempfile


@lru_cache(None)
def odd(n, r, w, z):
    # Newton identities on the alphabet of positive jets of one colour triplet.
    if not r:
        return int(n == w == z == 0)
    if n < r or not 0 <= w <= n or abs(z)>r:
        return 0
    total = 0
    for k in range(1, r+1):
        for degree in range(1, n//k+1):
            for j in range(min(w//k, degree)+1):
                for color in (-1,0,1):
                    total += (-1)**(k-1)*odd(n-degree*k, r-k, w-j*k, z-color*k)
    assert total % r == 0
    return total//r


def weight(n, r, b, w, z):
    if not b:
        return odd(n,r,w,z)
    assert b == 1
    return sum(odd(n-i-j-2,r,w-j-1,z-color) for i in range(n-1)
               for j in range(n-i-1) for color in (-1,0,1))


def dimension(n,r,b,w):
    def sing(v):
        return weight(n,r,b,v,0)-weight(n,r,b,v,1)
    return sing(w)-sing(w-1)


HERE = Path(__file__).resolve().parent
ENGINE = HERE.parent / "overlap_quantum_supercharge_rigidity_20261229" / "highest.cpp"
PIN = "f065c745d892b4e9d96f92a364493ec6d7a4ddef73d9674deb66cbb60c98fca9"


def jobs(end):
    for n,b,lo,hi in [(17,0,7,9),(17,1,7,8),(18,0,8,9),(19,0,8,9)]:
        if n <= end:
            for w in range(1,n//2+1):
                yield n-w,w,b,lo,hi


def compute(end, jobs_count, threads):
    from concurrent.futures import ThreadPoolExecutor
    if sha256(ENGINE.read_bytes()).hexdigest() != PIN:
        raise ValueError("The rank engine differs from the one used for this note")
    with tempfile.TemporaryDirectory() as d, ThreadPoolExecutor(jobs_count) as pool:
        exe = str(Path(d)/"highest")
        subprocess.run(["c++","-O3","-march=native","-fopenmp",str(ENGINE),"-o",exe],check=True)
        def run(job):
            return subprocess.check_output([exe,*map(str,job)],text=True,
                env=dict(os.environ,OMP_NUM_THREADS=str(threads),OMP_WAIT_POLICY="passive"))
        return "".join(pool.map(run,jobs(end)))


def parse(text,end):
    data = {}
    for line in text.splitlines():
        if not line.strip():
            continue
        a,w,r,b,m,q,v,p = map(int,line.partition("words")[0].replace(":","").split())
        if a+w > end:
            continue
        key = (a+w,w,r,b)
        assert key not in data and 0<=q<=v<=m and q<=p<=m
        assert dimension(a+w,r,b,w) == m,(key,m)
        data[key] = m,q,v,p
    expected = {(a+w,w,r,b) for a,w,b,lo,hi in jobs(end) for r in range(lo,hi+1)}
    assert set(data) == expected, (expected-set(data),set(data)-expected)
    return data


def check(data,end):
    for n,r,b in [(17,7,0),(17,7,1),(17,8,0),(18,8,0),(19,8,0)]:
        if n>end:
            continue
        counts = [0,0,0,0]
        for w in range(1,n//2+1):
            m,q,aug,_ = data[n,w,r,b]
            out = data[n,w,r+1,b][1]
            # A source in b contributes extra outgoing columns in b-1.
            extra = 0
            if b:
                _,ordinary,total,_ = data[n,w,r+1,b-1]
                extra = total-ordinary
            gap = m-aug-out-extra
            assert gap == 0,(n,r,b,w,m,q,aug,out,extra,gap)
            for i,x in enumerate((m,q+out,aug-q,extra)):
                counts[i] += x
        print("N,r,b",n,r,b,"dimension,tree,incoming,outgoing",*counts)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    parser = argparse.ArgumentParser()
    parser.add_argument("--end",type=int,choices=[17,18,19],default=19)
    parser.add_argument("--jobs",type=int,default=2)
    parser.add_argument("--threads",type=int,default=2)
    parser.add_argument("--rebuild",type=Path)
    parser.add_argument("--read",type=Path,default=HERE/"upper.txt")
    args = parser.parse_args()
    if args.rebuild:
        raw = compute(args.end,args.jobs,args.threads)
        args.rebuild.write_text(raw)
    else:
        raw = args.read.read_text()
    check(parse(raw,args.end),args.end)
