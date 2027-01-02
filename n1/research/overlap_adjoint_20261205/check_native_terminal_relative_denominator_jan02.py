"""Exact rational quaternion-subgroup exercise for terminal kernel minorization."""
from fractions import Fraction as F
from itertools import product
from random import Random

G=tuple((sgn,axis) for axis in range(4) for sgn in (1,-1))

def mul(x,y):
    a,i=x;b,j=y
    if i==0:return a*b,j
    if j==0:return a*b,i
    if i==j:return -a*b,0
    if (i,j) in ((1,2),(2,3),(3,1)):return a*b,6-i-j
    return -a*b,6-i-j

def inv(x):
    a,i=x
    return (a if i==0 else -a,i)

def s(x):
    a,i=x
    return 1-(a if i==0 else 0)

def run():
    rng=Random(20270102)
    cases=0
    for q in [F(1),F(4,5),F(1,2),F(1,5)]:
        Z=sum(q**s(u) for u in G)/len(G)
        def k(u,p): return q**s(mul(u,inv(p)))/Z
        assert all(sum(k(u,p) for u in G)/len(G)==1 for p in G)
        for trial in range(12):
            # Two positive measures, common arbitrary predictor history.
            H=range(4)
            Q={h:tuple(rng.choice(G) for _ in range(3)) for h in H}
            masses=[{h:F(rng.randrange(0,8),7) for h in H} for _ in range(2)]
            if not sum(masses[0].values()):masses[0][0]=F(1)
            # Mixed G depends on the actual history and on a retained terminal link.
            Gtest={(h,w):F(rng.randrange(0,6),5) for h in H for w in G}
            ft={u:F(rng.randrange(0,9),8) for u in product(G,repeat=2)}
            hf=sum(ft.values())/len(ft)
            assert hf>0
            lo=q**4*hf/Z**2; hi=hf/Z**2
            totals=[]; chart=[]
            for mass in masses:
                tt=F(0); fg=F(0); chart_mass=F(0)
                for h in H:
                    for u in product(G,repeat=3):
                        density=mass[h]*k(u[0],Q[h][0])*k(u[1],Q[h][1])*k(u[2],Q[h][2])/len(G)**3
                        tt+=density*Gtest[h,u[2]]
                        fg+=density*Gtest[h,u[2]]*ft[u[:2]]
                        chart_mass+=density*ft[u[:2]]
                assert lo*tt<=fg<=hi*tt
                assert lo*sum(mass.values())<=chart_mass<=hi*sum(mass.values())
                totals.append(sum(mass.values())); chart.append(chart_mass)
            assert chart[0]>0
            relative_chart=chart[1]/chart[0]
            ratio=totals[1]/totals[0]
            assert q**4*relative_chart<=ratio<=relative_chart/q**4
            cases+=1
    print(f'PASS: {cases} exact rational conditional-history cases, all predictor choices and positive marked/vacuum ratio bounds.')

if __name__=='__main__':run()
