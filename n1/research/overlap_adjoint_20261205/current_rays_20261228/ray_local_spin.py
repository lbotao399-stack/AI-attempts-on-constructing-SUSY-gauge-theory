"""One mixed derivative above a positive current line at triangular energy."""
from functools import lru_cache
from collections import defaultdict
from itertools import combinations
from math import comb
assert __debug__
P=1000003
assert all(P%k for k in range(2,1001))
def rank(cols):
    b={}
    for row in cols:
        x={k:v%P for k,v in row.items() if v%P}
        while x:
            j=max(x)
            t=x[j]
            if j not in b:
                r=pow(t,-1,P)
                b[j]={k:v*r%P for k,v in x.items()}
                break
            for k,v in b[j].items():
                w=(x.get(k,0)-v*t)%P
                if w:x[k]=w
                else:x.pop(k,None)
    return len(b)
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
        return rank(chain(map(boundary,C(k,w)),map(lower,v)))-len(v)
    n=len(C(r,w))-len(C(r,w+1))
    a=test(r)
    b=test(r+1)
    print('x y r w n',x,y,r,w,n,'ranks',a,b,'bound',n-a-b,flush=True)
if __name__=='__main__':
    for z in argv[1:] or ['10,3,6,3','10,3,6,5']:
        run(*map(int,z.split(',')))
