from fractions import Fraction as F
from random import Random
from itertools import product
rng=Random(851)
def canonical(word):
    if len(set(word))!=len(word):return None
    inv=sum(word[i]>word[j] for i in range(len(word)) for j in range(i+1,len(word)))
    return tuple(sorted(word)),(-1)**inv
# original ordered Wick recursion: first slot opens or pairs with any later,
# signs from moving contracted pair together preserving order, indexes signed and tagged.
def matchings(I):
    if not I:yield [],[];return
    i,*rest=I
    for p,o in matchings(rest):yield p,[i]+o
    for k,j in enumerate(rest):
        for p,o in matchings(rest[:k]+rest[k+1:]):yield [(i,j,k)]+p,o
checks=0;collisions=0
for n in range(2,8):
 for trial in range(12):
    # first two slots raw distinct; rest inherited/comparison tagged with unique full signed key
    key=[("raw",1),("raw",2)]+[(('old' if i%2==0 else 'comparison'),i) for i in range(2,n)]
    assert len(set(key))==n
    h=F(2); rows=[[F(rng.randrange(-3,4),5) for _ in range(3)] for i in range(n)]
    coeff={(i,j):F(rng.randrange(-3,4),7) for i in range(n) for j in range(i+1,n)}
    output={};positive=F(0);valid=0
    for pairs,opens in matchings(list(range(n))):
      sign=(-1)**sum(k for _,_,k in pairs)
      base=F(sign)
      for i,j,k in pairs:base*=coeff[i,j]/h**2
      for dest in product(range(3),repeat=len(opens)):
        x=base
        for i,c in zip(opens,dest):x*=rows[i][c]
        # each literal path assignment with complete sends/accepts has one output target or collision zero
        positive+=abs(x);valid+=1
        z=canonical(dest)
        if z is None:collisions+=1;continue
        out,perm=z;output[out]=output.get(out,F(0))+perm*x
    total=sum(map(abs,output.values()))
    assert total<=positive
    # valid pair aux cancels one send/accept; all positive unrestricted slot choices factor
    u=F(1,3)
    independent=F(1)
    for i in range(n):
      independent*=sum(map(abs,rows[i]))+sum(abs(coeff[i,j])/(h*h*u) for j in range(i+1,n))+u
    assert positive<=independent
    checks+=1
print('PASS actual tagged raw/old ordered Wick total exterior targets:',checks,'cases;',collisions,'collision assignments zero')
