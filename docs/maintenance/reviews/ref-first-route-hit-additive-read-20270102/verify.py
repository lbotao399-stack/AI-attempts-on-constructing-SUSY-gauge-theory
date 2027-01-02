from random import Random
rng=Random(432)
# Structural parser operations preserve union even with overlapping sets.
# Abstract finite labels; hard children are actual (2e,2e+1) on one native direction.
def bu(s,f):return set().union(*(f(x) for x in s)) if s else set()
def merge(a,b):return [a[0]+b[0]]+[a[i]|b[i] for i in range(1,5)]
def parse(rec):
    reads,gr,gc,struct,z=rec
    S=lambda tag:{e for t,e in reads if t==tag}
    D=lambda tag,e:{(e+tag)%17, e%17}
    E=lambda tag:S(tag)|bu(S(5),lambda e:D(tag,e))
    half=lambda e:{2*e,2*e+1}
    tree=lambda e:{e,e^1,(e+3)%34}
    mid=E(1)|bu(E(2),lambda e:{e,(e+1)%17})
    raw=E(0)|gr|bu(mid,half)|bu(bu(E(3),half),tree)
    coarse=gc|bu(E(4),lambda e:{e,(e+2)%17})|bu(E(2),lambda e:{e,(e+1)%17})
    supp=struct|bu(raw,lambda e:{e//2,((e+1)%34)//2})|bu(coarse,lambda e:{e,(e+1)%17})|S(6)|S(7)|S(8)|{e//3 for e in z}
    used={i for i in range(102) if i//3 in raw}|z
    windows=bu(used,lambda i:{i//3,(i//3+1)%34,(i//3+2)%34})
    return raw,coarse,supp,used,windows
for _ in range(1000):
    rec=lambda:[[(rng.randrange(9),rng.randrange(17)) for i in range(40)]]+[{rng.randrange(q) for j in range(10)} for q in (34,17,17,102)]
    a,b=rec(),rec();c=parse(merge(a,b))
    assert all(x==y|z for x,y,z in zip(c,parse(a),parse(b)))
print('PASS 5000 exact literal closure-union checks')
