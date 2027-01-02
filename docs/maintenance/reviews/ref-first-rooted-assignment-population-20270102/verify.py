from fractions import Fraction as Q
from itertools import product
from random import Random
rng=Random(432)
count=0
# Open: ('o',path,price), send: ('s',partner,path,price), accept: ('a',path,1).
for n in range(1,7):
    u=Q(2,3)
    rows=[]
    for i in range(n):
        xs=[('o',-1,0,Q(1,4)),('o',-1,1,Q(1,5)),('a',-1,-1,Q(1))]
        if i+1<n:xs += [('s',i+1,0,Q(1,9)),('s',i+1,1,Q(1,6))]
        rows.append(xs)
    def aux(t):return {'o':Q(1),'s':1/u,'a':u}[t[0]]
    v=lambda t:t[-1]*aux(t)
    r=max(sum(map(v,row)) for row in rows)
    hits=[[rng.choice([0,1]) if t[0]!='a' else 0 for t in row] for row in rows]
    R=[sum(v(t)*b for t,b in zip(row,hh)) for row,hh in zip(rows,hits)]
    union=Q(0);one=[Q(0)]*n
    for ids in product(*(range(len(x)) for x in rows)):
        d=[rows[i][j] for i,j in enumerate(ids)]
        send={i:t[1] for i,t in enumerate(d) if t[0]=='s'}
        accept={i for i,t in enumerate(d) if t[0]=='a'}
        if set(send.values())!=accept or len(set(send.values()))!=len(send):continue
        w=Q(1);a=Q(1)
        for t in d:w*=t[-1];a*=aux(t)
        assert a==1
        h=[hits[i][j] for i,j in enumerate(ids)]
        if any(h):union+=w
        for i in range(n):one[i]+=w*h[i]
        count+=1
    assert all(one[i]<=R[i]*r**(n-1) for i in range(n))
    assert union<=sum(R)*r**(n-1)
print(f'PASS {count} exact valid augmented matching/physical hit checks')
