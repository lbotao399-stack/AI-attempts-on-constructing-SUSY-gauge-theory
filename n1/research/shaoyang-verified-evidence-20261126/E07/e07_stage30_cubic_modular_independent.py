"""Independent geometry/read check and second finite-field replay for E07."""
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from itertools import combinations
from pathlib import Path

p = Path(__file__).with_name("e07_stage30_cubic_modular.py")
raw = p.read_bytes()
assert sha256(raw).hexdigest()=="e5925b557affaad7a9da2a5685fa6b755dee7ec9795c11723b94d976742c45ab"

def step(x, d, direction):
    y=list(x); y[d]=(y[d]+direction)%3
    return tuple(y)

origins=[(0,0,0,0),(1,1,1,1)]
marks={(step(x,2,1),1) for x in origins}
variables={((0,0,1,1),2),((0,0,1,2),2)}
for x in origins:
    reads=[]
    for i,j in combinations(range(4),2):
        a=[(i,1),(j,1),(i,-1),(j,-1)]
        for k in range(4):
            v=x
            for direction,sg in a[k:]+a[:k]:
                t=step(v,direction,sg)
                reads.append((v if sg==1 else t,direction))
                v=t
            assert v==x
    assert len(reads)==96 and not (set(reads)&variables)
    assert sum(link in marks for link in reads)==1

src=raw.decode()
assert src.count("P=65537; ii=256")==1
for prime,i,expected in [(65537,256,53995),(40961,14541,26157)]:
    assert i*i%prime==prime-1
    alt=src.replace("P=65537; ii=256",f"P={prime}; ii={i}")
    output=StringIO()
    with redirect_stdout(output):
        env={}
        exec(compile(alt,str(p),"exec"),env)
    assert int(env["delta"][2,0])==expected
    print(f"field {prime}, i={i}, mixed source (2,0)={expected}")
    if prime==65537:
        assert output.getvalue()==p.with_suffix(".log").read_text()
print("exact check: both original clover read sets omit the varied links and each includes one fixed mark")
