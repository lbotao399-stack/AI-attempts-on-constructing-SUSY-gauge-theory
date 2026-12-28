"""Exact lower bounds for odd color spins in three two-ray cones."""
from collections import defaultdict
from functools import lru_cache
P=127
assert __debug__ and all(P%i for i in range(2,12))
@lru_cache(None)
def masks(n):
    one=((1<<(16*n))-1)//65535
    return one,127*one,one<<7
def modlane(x):
    one,mask,carry=masks((x.bit_length()+4095)//4096*256)
    z=(x&mask)+((x>>7)&mask)
    c=(z+one)&carry
    return z-c+(c>>7)
def rank(cols):
    rows={}
    pivots={}
    for col in cols:
        x=0
        for r,v in col.items():
            if v%P:
                n=16*rows.setdefault(r,len(rows))
                x+=v%P<<n
        while x:
            n=(x.bit_length()-1)//16*16
            t=x>>n
            assert 0<t<P
            if n not in pivots:
                pivots[n]=modlane(x*pow(t,-1,P))
                break
            x=modlane(x+(P-t)*pivots[n])
    return len(pivots)
from sys import argv
def vectors(x,y,r,w):
    def walk(x,y,r,w,start):
        if abs(w)>r or x+y<r:return
        if r==0:
            if x==y==0:yield ()
            return
        for i in range(start[0],x//r+1):
            for j in range(int(i==0),y+1):
                if (i,j)<start[:2]:continue
                if i*r==x and j*r>y:break
                for u in range(3):
                    z=i,j,u
                    if z<=start:continue
                    for rest in walk(x-i,y-j,r-1,w-u+1,z):yield (z,)+rest
    return walk(x,y,r,w,(0,0,0))
def boundary(t):
    col=defaultdict(int)
    for i,(a,b,u) in enumerate(t):
        for j in range(i+1,len(t)):
            x,y,v=t[j]
            if u==v:continue
            m=a+x,b+y,u+v-1
            w=t[:i]+t[i+1:j]+t[j+1:]
            if m in w:continue
            l=sum(t0<m for t0 in w)
            col[w[:l]+(m,)+w[l:]]+=(-1)**(i+j-1+l)*(v-u)
    return col
from itertools import chain
def lower(t):
    out={}
    for i,(a,b,u) in enumerate(t):
        if not u:continue
        m=a,b,u-1
        if m in t:continue
        out[t[:i]+(m,)+t[i+1:]]=u
    return out
def run(x,y,r,w):
    sizes={}
    def C(k,n):
        if (k,n) not in sizes:sizes[k,n]=list(vectors(x,y,k,n))
        return sizes[k,n]
    def test(k):
        v=C(k-1,w+1)
        return rank(chain(map(lower,v),map(boundary,C(k,w))))-len(v)
    n=len(C(r,w))-len(C(r,w+1))
    a=test(r)
    b=test(r+1)
    print('x y r w n',x,y,r,w,n,'ranks',a,b,'bound',n-a-b,flush=True)
if __name__=='__main__':
    v=sum(j<<(16*j) for j in range(16003))
    assert modlane(v)==sum((j%P)<<(16*j) for j in range(16003))
    print('lane control PASS')
    for z in argv[1:] or [f'{x},{13-x if x==10 else 12-x},6,{s}' for x in (10,8,7) for s in (5,3,1) if x!=10 or s!=1]:
        run(*map(int,z.split(',')))
