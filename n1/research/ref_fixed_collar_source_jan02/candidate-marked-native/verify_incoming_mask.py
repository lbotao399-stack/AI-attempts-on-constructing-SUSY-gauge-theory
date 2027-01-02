"""Exact rational finite all-state frozen-mask and incoming split checks."""
import sympy as S
from itertools import product
import random
# Import exact helper definitions without starting the previous replay.
exec(open('verify_outgoing_car.py').read().split('checks=0')[0])
checks=0
for d,m in [(3,1),(4,2),(4,1)]:
    for f in [list(range(m)),list(reversed(range(d-m,d)))]:
        D=[j for j in range(d) if j not in f]
        Gamma=S.diag(*[(-1)**len(occ(t,m)) for t in range(2**m)])
        for sbit in range(2**len(D)):
            s=sum(1<<D[j] for j in range(len(D)) if sbit>>j&1)
            pail=hoist(d,f,s).T
            for j in D:
                sign=(-1)**len([i for i in occ(s,d) if i<j])
                for creator in [False,True]:
                    L=put(d,j) if creator else put(d,j).T
                    live=(s>>j&1)==creator
                    expected=sign*Gamma*hoist(d,f,s^(1<<j)).T if live else S.zeros(2**m,2**d)
                    assert pail*L==expected; checks+=1
            # All discarded ordered words of length <=3, including repeats.
            for k in [0,1,2,3]:
                for word in product([(j,c) for j in D for c in [0,1]],repeat=k):
                    w=pail; t=s; coeff=1; alive=True
                    for j,c in word:
                        w=w*(put(d,j) if c else put(d,j).T)
                        if not alive:continue
                        if (t>>j&1)!=c:alive=False;continue
                        coeff*=(-1)**len([i for i in occ(t,d) if i<j]);t^=1<<j
                    assert w==(coeff*Gamma**k*hoist(d,f,t).T if alive else S.zeros(2**m,2**d)); checks+=1
# Complete ordered split after actual transmission, arbitrary original state.
for case in range(5):
    d,m=4,2; f=rng.sample(range(d),m);D=[i for i in range(d) if i not in f]
    s=sum(1<<i for i in D if rng.choice([0,1]));A=unimod(d);B=A.inv().T
    Z=unimod(m);Zi=Z.inv();c=S.Rational(case+1,3);z=S.Rational(case%2+1,2)
    pail=hoist(d,f,s).T;Gamma=S.diag(*[(-1)**len(occ(t,m)) for t in range(2**m)])
    TA=quant(A);TZ=quant(Z);T=z*TZ*c*pail*TA
    word=[(S.eye(d)[:,rng.randrange(d)]+S.I*S.eye(d)[:,rng.randrange(d)],rng.choice([0,1])) for _ in range(3)]
    op=S.eye(2**d);rows=[]
    for v,cr in word:
        op=op*(create(v) if cr else remove(v))
        w=(A if cr else B)*v
        rows.append([(j,cr,w[j] if cr else S.conjugate(w[j])) for j in range(d)])
    expanded=S.zeros(2**m,2**d)
    for ww in product(*rows):
        alpha=S.prod(v for j,cr,v in ww)
        if alpha==0:continue
        ret=[(f.index(j),cr) for j,cr,v in ww if j in f]
        dis=[(j,cr) for j,cr,v in ww if j in D]
        sign=(-1)**sum(1 for i in range(len(ww)) for k in range(i+1,len(ww)) if ww[i][0] in D and ww[k][0] in f)
        r=S.eye(2**m)
        for i,cr in ret:
            # pass retained letter through actual scaleZ: create(Zv), remove(Zinv^dag v)
            v=(Z if cr else Zi.T)*S.eye(m)[:,i]
            r=r*(create(v) if cr else remove(v))
        mask=s
        for j,cr in dis:
            if (mask>>j&1)!=cr:sign=0;break
            sign*=(-1)**len([i for i in occ(mask,d) if i<j]);mask^=1<<j
        if sign:
            expanded+=alpha*sign*r*Gamma**len(dis)*z*TZ*c*hoist(d,f,mask).T*TA
    assert (T*op-expanded).applyfunc(S.expand)==S.zeros(2**m,2**d);checks+=1
print(f'PASS {checks} exact full-matrix frozen-mask, parity, ordered incoming split identities.')
