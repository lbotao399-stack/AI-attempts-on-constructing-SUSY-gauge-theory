"""Joint color bounds for the central ten-odd minimal configuration."""
from collections import defaultdict
from math import prod
P=1000003
assert __debug__ and all(P%i for i in range(2,1001))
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
def basis(s,k):
    if not s:
        if k==0:yield ()
        return
    for u in range(min(k,2*s[0])+1):
        for v in basis(s[1:],k-u):yield (u,)+v
def mat(s,w,pairs):
    k=sum(s)-w
    for row in basis(s,k):
        col={}
        for i,a in enumerate(row):
            if a:col[(-1,row[:i]+(a-1,)+row[i+1:])]=a
        for n,(i,j) in enumerate(pairs):
            assert s[j]==1
            u,v=row[i],row[j]
            c=s[i]*v-u
            if c:
                out=list(row)
                out[i]=u+v-1
                out[j]=-1
                col[n,tuple(out)]=c
        yield col
def test(s,w,pairs):
    dim=sum(1 for _ in basis(s,sum(s)-w))
    m=[dim-rank(mat(s,w,pairs[:k])) for k in range(len(pairs)+1)]
    print('s',s,'w',w,'dim',dim,'kernel',m,flush=True)
    return m
if __name__=='__main__':
    for w in range(11):
        test((3,1,2,1,3),w,[(0,1),(2,1),(2,3),(4,3)])
