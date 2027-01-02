"""One sparse probe per curvature pair. Check the actual mixed slot order."""
from itertools import product, combinations, combinations_with_replacement
from fractions import Fraction as Q

axes=range(4)
planes=list(combinations(axes,2))
zero=(0,)*4


def step(j):
    return tuple(int(i==j) for i in axes)


def incidences(n,x,i):
    out={}
    for r,s in planes:
        if i not in (r,s):
            continue
        sign=1 if i==r else -1
        other=tuple((v-(j==r+s-i))%n[j] for j,v in enumerate(x))
        out[x,(r,s)]=sign
        out[other,(r,s)]=-sign
    return out


def check_shape(n):
    quadratic=fourth=0
    for p,q in combinations_with_replacement(planes,2):
        r,s=p
        k,l=q
        if set(p)&set(q):
            if p==q:
                states=[(step(s),r),(step(r),s)]
            else:
                common,=set(p)&set(q)
                a,=set(p)-{common}
                b,=set(q)-{common}
                states=[(step(common),a),(step(b),common)]
            f,g=(incidences(n,*e) for e in states)
            readings=[(u,v,a*b) for (x,u),a in f.items() for (y,v),b in g.items() if x==y]
            assert len(readings)==1 and readings[0][:2]==(p,q) and abs(readings[0][2])==1
            quadratic+=1
        else:
            states=[(zero,r),(zero,s),(step(r),s),(step(l),k)]
            f=[incidences(n,*e) for e in states]
            readings=[]
            for j in axes:
                common=set.intersection(*(set(f[i]) for i in axes if i!=j))
                for x,u in common:
                    for (y,v),coef in f[j].items():
                        if x!=y:
                            continue
                        for i in axes:
                            if i!=j:
                                coef*=f[i][x,u]
                        readings.append((j,u,v,coef))
            assert readings==[(3,p,q,1)]
            fourth+=1
    assert (quadratic,fourth)==(18,3)


def check_seams():
    for n in (2,4,6):
        for i in range(n):
            out=Q(0)
            for j in range(n):
                lifts=[j-i+k*n for k in (-1,0,1)]
                ties=[x for x in lifts if abs(x)==min(map(abs,lifts))]
                def signed(r):
                    return -1 if (i+r-j)//n%2 else 1
                diff=sum(signed(r)*r for r in lifts if abs(r)==1)
                out+=Q(diff*sum(signed(r)*r for r in ties),2*len(ties))
            assert out==1


if __name__=='__main__':
    for n in product([2,4],repeat=4):
        check_shape(n)
    check_seams()
    print('16 shapes, 18 quadratic and 3 quartic probes isolate all assigned slots; AP moments passed')
