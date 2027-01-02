"""Finite exact support and SU2 strict predictor-margin diagnostics.
Does not claim native compilation or actual full local selected population.
"""
import random, math
rng=random.Random(20270102)
for _ in range(1200):
    n=20; rows=range(35)
    patches=[set(rng.sample(range(n),rng.randrange(1,8)))|{i} for i in range(n)]
    pot=[set(rng.sample(range(n),rng.randrange(1,8))) for a in rows]
    sel={a for a in rows if rng.randrange(2)}
    direct=set(rng.sample(sorted(sel),min(len(sel),rng.randrange(4))))
    F=set(rng.sample(range(n),rng.randrange(5)))
    Q=F|set().union(*(pot[a] for a in direct))
    P=set().union(*(patches[i] for i in Q))
    local=direct|{a for a in sel if pot[a]&P}
    assert all(not pot[a]&patches[i] for i in Q for a in sel-local)
    # A column restriction j_x from arbitrary coefficients with
    # original structural zero outside potential: omitted rows cannot change it.
    f=[rng.randrange(-9,10) for a in rows]
    f2=[f[a] if a in local else rng.randrange(-99,100) for a in rows]
    for i in Q:
        for x in patches[i]:
            lx=[rng.randrange(-4,5) if a in sel and x in pot[a] else 0 for a in rows]
            assert sum(lx[a]*f[a] for a in rows)==sum(lx[a]*f2[a] for a in rows)

def mul(q,r):
    a,b,c,d=q; e,f,g,h=r
    return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)
def inv(q):return (q[0],-q[1],-q[2],-q[3])
def norm(q):return math.sqrt(sum(v*v for v in q))
one=(1.,0.,0.,0.)
def chord(q):return norm(tuple(x-y for x,y in zip(q,one)))
def smallquat(e):
    q=[rng.gauss(0,1) for i in range(3)]; n=norm(q)
    ang=rng.uniform(-e/2,e/2)
    return (math.cos(ang),*(math.sin(ang)*x/n for x in q))
for _ in range(500):
    m=rng.randrange(2,8); o=rng.randrange(1,5); P=4; L=3; eps=1e-4
    # Genuine exact rooted minimizers for an all-pair pure gauge bank.
    f=[one]+[smallquat(eps) for i in range(m-1)]
    W=[[mul(inv(f[i]),f[j]) for j in range(m)] for i in range(m)]
    trial=sum(chord(W[i][j])**2 for i in range(m) for j in range(m))
    cost=sum(chord(mul(mul(f[i],W[i][j]),inv(f[j])))**2 for i in range(m) for j in range(m))
    assert cost<1e-20 and cost<=trial+1e-20
    K=(m*math.sqrt(o)+1)*P
    assert all(chord(q)<=K*eps for q in f)
    conn=[mul(mul(f[rng.randrange(m)],smallquat(L*eps)),inv(f[rng.randrange(m)])) for j in range(5)]
    C=2*K+L
    assert max(map(chord,conn))<C*eps
    w=[rng.random() for _ in conn]; total=sum(w); w=[x/total for x in w]
    avg=[sum(w[j]*q[i] for j,q in enumerate(conn)) for i in range(4)]
    assert 1-norm(avg)<=C*C*eps*eps/2+1e-14
    assert norm(avg)>0
for _ in range(300):
    # Eventual arithmetic with actual floor and fixed constants.
    r=rng.randrange(100_000_000,10_000_000_000); R=r//100_000
    b=rng.randrange(10_000); c=rng.randrange(100_000)
    if 3*b+c<=r/100:
        assert r/20+28*R+3*b+c<r/5
print('PASS 1200 one-shot original own-window source incidence; 500 SU2 normalized connector threshold checks; 300 fixed-scale margin cases')
