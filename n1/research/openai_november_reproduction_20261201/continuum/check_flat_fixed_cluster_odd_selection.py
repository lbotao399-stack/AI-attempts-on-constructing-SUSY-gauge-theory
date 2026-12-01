"""Color-diagonal Gaussian contraction check for a non-cubic odd invariant."""
from collections import defaultdict
from itertools import permutations
from fractions import Fraction as Q

def sign(p):
    return (-1)**sum(a>b for i,a in enumerate(p) for b in p[i+1:])

def contractions(word, n, flavor):
    if n==0:return {word:Q(1)}
    out=defaultdict(Q)
    # Contract the first omitted field to avoid duplicate matching orders.
    for i in range(len(word)):
        for j in range(i+1,len(word)):
            a,c=word[i]; b,d=word[j]
            if c!=d: continue
            for right,val in contractions(word[i+1:j]+word[j+1:],n-1,flavor).items():
                out[word[:i]+right] += (-1)**(j-i-1)*Q(a+b+flavor,1+abs(a-b))*val
    return out

checks=0
for k in range(1,13):
    for rank in (1,3,5):
        out=defaultdict(Q)
        for abc in permutations(range(3)):
            for d in range(3):
                w=tuple(enumerate((*abc,d,d),1))
                for r,v in contractions(w,(5-rank)//2,k).items():
                    out[r]+=sign(abc)*v
        assert any(out.values()) == (rank>=3)
        checks+=1
print(f"{checks} exact color-invariant odd Wick rank checks passed")
