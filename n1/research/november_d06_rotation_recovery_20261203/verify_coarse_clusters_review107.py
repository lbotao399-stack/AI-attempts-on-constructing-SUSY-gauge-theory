"""Independent exact free-word verification of all actual filling rows and geometry.
No claim of sampling the original signed law."""
from itertools import product, combinations
from fractions import Fraction as F

zero=(0,)*4

def sgn(s): return 1 if s>0 else -1

def move(x,s):
    x=list(x); x[abs(s)-1]+=sgn(s); return tuple(x)

def traverse(word, x=zero, mod=None):
    seq=[]
    for s in word:
        y=move(x,s)
        if mod is not None:y=tuple(a%mod for a in y)
        seq.append((x if s>0 else y,abs(s),sgn(s)));x=y
    return seq,x

def inverse(seq):return [(x,a,-s) for x,a,s in reversed(seq)]

def reduce(seq):
    out=[]
    for x,a,s in seq:
        if out and out[-1]==(x,a,-s):out.pop()
        else:out.append((x,a,s))
    return out

def fill(source, mod=None):
    word=list(source);ans=[];ct=0
    while word:
        k=next((i for i in range(len(word)-1) if word[i]==-word[i+1]),None)
        if k is not None:
            del word[k:k+2];continue
        k=next((i for i in range(len(word)-1) if abs(word[i])>abs(word[i+1])),None)
        assert k is not None
        p,x=traverse(word[:k],mod=mod)
        a,b=word[k:k+2]
        ab,_=traverse([a,b],x,mod);ba,_=traverse([b,a],x,mod)
        sq=ab+inverse(ba)
        assert len(set((x,i) for x,i,s in sq))==4
        ans.extend(p+sq+inverse(p))
        word[k:k+2]=[b,a];ct+=1
    assert reduce(ans)==reduce(traverse(source,mod=mod)[0])
    return ct,ans

def test_rows():
    total=0;maxct=0
    for r in product(range(3),repeat=4):
        for a in range(1,5):
            tau=[i+1 for i in range(4) for _ in range(r[i])]
            word=tau+[a]*3+[-s for s in reversed(tau)]+[-a]*3
            for mod in (None,6,9,12):
                k,filled=fill(word,mod);maxct=max(k,maxct)
                if mod is None:
                    for x,i,s in filled:
                        y=move(x,i)
                        assert all(0<=xj<=r[j]+3*(j==a-1) for j,xj in enumerate(x))
                        assert all(0<=yj<=r[j]+3*(j==a-1) for j,yj in enumerate(y))
                total+=1
    assert maxct==18
    return total

# Check the odd-vs-even admissible divisor sequence of the N=36*3^(2n) family.
def test_calendar():
    ct=0
    for n in range(1,80):
        N=36*3**(2*n)
        ds=sorted([d*3**j for j in range(2*n+3) for d in (1,2)])
        assert all(N % l==0 and N//l%2==0 for l in ds)
        assert all(a<b<=2*a for a,b in zip(ds,ds[1:]))
        ct+=len(ds)
    return ct

# Algebra of signed vs absolute with an arbitrary positive mark and
# adversarial sign placements. Explicitly test the factor-of-two correction.
def test_sign():
    ct=0
    for ws in product((1,-1,2,-2),repeat=5):
        for hs in product((F(1,3),F(3,1)),repeat=5):
            sig=sum(h*w for h,w in zip(hs,ws));ab=sum(h*abs(w) for h,w in zip(hs,ws))
            neg=sum(abs(w) for w in ws if w<0)
            assert ab<=abs(sig)+2*max(hs)*neg
            ct+=1
    return ct
if __name__=='__main__':
    print("PASS",test_rows(),"noncommuting filling identities;",test_calendar(),
          "admissible divisor entries;",test_sign(),"exact signed/absolute configurations")
