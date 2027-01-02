from random import Random
from fractions import Fraction as F
r=Random(781121)
def prod(xs):
    a=F(1)
    for x in xs:a*=x
    return a
for _ in range(10000):
    n=r.randrange(1,10)
    chi={e:F(r.randrange(6),5) for e in range(25)}
    # Fixed local complete label records, including original ordered rare
    # argument list and selected ordinal, not just their support union.
    loc=[]
    for k in range(n):
        args=[r.randrange(25) for _ in range(r.randrange(1,8))]
        i=r.randrange(len(args))
        # Fixed roles, prior basis/mark and original region/physical path labels.
        loc.append((k,args,i,F(r.randrange(-4,5),5),tuple(r.sample(range(50),3))))
    p1=loc+[(k+100,[1,2],1,F(8),()) for k in range(r.randrange(6))]
    p2=loc+[(k+200,[3,4],0,F(9),()) for k in range(r.randrange(6))]
    def project(p):return [v for v in p if v[0]<n]
    def rare(args,i):return (1-chi[args[i]])*prod(chi[e] for e in args[:i])
    def evalproj(p):
        return prod(rare(a,i)*v for k,a,i,v,_ in project(p))
    assert project(p1)==project(p2)
    assert evalproj(p1)==evalproj(p2)
    # Original region product ordered by reversed original row index, including empty words.
    rows=[[(F(r.randrange(-3,4),5),tuple(r.sample(range(40),r.randrange(4)))) for _ in range(r.randrange(1,6))] for k in range(n)]
    rev=list(reversed(rows))
    selected=[(i,r.randrange(len(row))) for i,row in enumerate(rev)]
    r.shuffle(selected)
    chosen=[rev[i][j] for i,j in sorted(selected)]
    words=list(reversed(chosen))
    assert tuple(x for _,w in reversed(words) for x in w)==tuple(x for _,w in chosen for x in w)
    assert prod(a for a,_ in reversed(words))==prod(a for a,_ in chosen)
print('10000 exact local projection, actual ordered prefix and reversed word-product tests PASS')
