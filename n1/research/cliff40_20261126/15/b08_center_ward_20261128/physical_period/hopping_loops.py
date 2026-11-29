"""Enumerate rooted Wilson hopping traces modulo cyclic order and reversal."""
import argparse
from collections import Counter
from functools import lru_cache
from fractions import Fraction
def cyclic(word):
    return min(u[i:]+u[:i] for u in (word,tuple(d^1 for d in reversed(word))) for i in range(len(u)))
@lru_cache(None)
def spin(word):
    # Unnormalized product of (1 +/- gamma_mu); basis uses ascending gamma indices.
    co=[1]+[0]*15
    for d in word:
        mask=1<<(d//2)
        out=co.copy()
        for k,v in enumerate(co):
            sign=(-1 if (k//(2*mask)).bit_count()%2 else 1)*(-1 if d%2==0 else 1)
            out[k^mask]+=v*sign
        co=out
    return Fraction(4*co[0],2**len(word))
def plan(n):
    words=Counter()
    def rec(w,pos):
        if len(w)==n:
            if w[-1]!=(w[0]^1):
                words[cyclic(w)]+=1
            return
        for d in range(8):
            if w and d==(w[-1]^1):continue
            j=d//2
            x=list(pos);x[j]+=1 if d%2==0 else -1
            if sum(map(abs,x))<=n-1-len(w):rec(w+(d,),x)
    rec((),[0]*4)
    return [(key,v*spin(key)) for key,v in sorted(words.items()) if spin(key)]
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('max_degree',type=int,choices=(4,6,8))
    args=parser.parse_args()
    for degree in range(4,args.max_degree+1,2):
        for word,weight in plan(degree):
            assert weight.denominator==1
            print(''.join(map(str,word)),weight.numerator)
