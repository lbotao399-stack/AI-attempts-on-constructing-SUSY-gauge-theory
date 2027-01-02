"""Weyl characters of SU(3) radial jets, before and after the linear equations."""
from math import comb
from collections import defaultdict

# Use simple-root coordinates. Record twice the mass dimension and
# the ordinary number of constituent quanta as independent gradings.
def counts(top, positive, rank, on_shell=False):
    out = {(0,0,0,0,0): 1}
    roots = [(0,0,rank)]
    for a,b in positive:
        roots += [(a,b,1),(-a,-b,1)]
    for w in range(3,top+1):
        ferm = w%2
        l = (w-3)//2
        n = 4*comb(l+3,3) if ferm else 4*comb(l+4,3)-comb(l+5,3)
        if on_shell:
            n=2*(l+1)*(l+2 if ferm else l+3)
        for a,b,d in roots:
            new = defaultdict(int)
            for (i,x,y,f,k),v in out.items():
                for m in range((top-i)//w+1):
                    c = comb(n*d,m) if ferm else comb(n*d+m-1,m)
                    new[i+m*w,x+a*m,y+b*m,f+ferm*m,k+(1-ferm)*m] += c*v
            out = new
    for a,b in positive:
        new = defaultdict(int)
        for (i,x,y,f,k),v in out.items():
            new[i,x,y,f,k] += v
            new[i,x+a,y+b,f,k] -= v
        out = new
    result = defaultdict(int)
    for (i,x,y,f,k),v in out.items():
        if x==y==0:
            assert v>=0
            result[i,f,k]=v
    return result,[sum(v for (j,f,k),v in result.items() if j==i) for i in range(top+1)]

if __name__ == "__main__":
    su2,d2 = counts(14,[(1,0)],1)
    su3,d3 = counts(16,[(1,0),(0,1),(1,1)],2)
    assert d2[6:11]==[6,24,85,196,460]
    assert d3[6:11]==[6,24,85,200,496]
    assert su3[9,3,0]==comb(6,3)+comb(4,3)
    assert su3[10,2,1]==6*(comb(5,2)+comb(4,2))
    assert su3[12,0,3]==comb(6,3)+comb(8,3)
    print("radial singlets, SU(2) by half steps",d2)
    print("radial singlets, SU(3) by half steps",d3)
    independent = [sum((-1)**k*comb(4,k)*d3[j-2*k]
                       for k in range(5) if j-2*k>0)
                   for j in range(len(d3))]
    assert independent[6:11]==[6,24,61,104,192] and min(independent)>=0
    for j in range(1,len(d3)):
        assert sum(comb(i+3,3)*independent[j-2*i]
                   for i in range(j//2+1))==d3[j]
    print("octet polynomial generators before equations",independent)
    _,free2=counts(12,[(1,0)],1,on_shell=True)
    _,free3=counts(16,[(1,0),(0,1),(1,1)],2,on_shell=True)
    assert free2[6:]==[6,24,69,156,318,636,1253]
    assert free3[6:]==[6,24,69,160,354,792,1758,3840,8508,19128,42966]
    assert [u-v for u,v in zip(d3[6:],free3[6:])]==[0,0,16,40,142,348,932,2200,5444,13096,32154]
    print("on-shell singlets, SU(3) by half steps",free3)
