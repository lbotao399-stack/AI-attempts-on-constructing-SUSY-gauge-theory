"""Exact small identities for the centered block and the joint Schur formula."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from matrix import add, block, ident, kron, mul, pf, scale, tr
from finite import exterior


def constants():
    b,c = Q(7071,10000),Q(1,95)
    assert b*b < Q(1,2)
    for w,target in ((Q(1,8),Q(154379375,47519512328)), (Q(1,16),Q(2014429375,190078049312))):
        assert ((1-w)**2/2-1+7*b/(7+b))/(7+b)==target
    assert target>c
    alpha=Q(1,200000)
    assert 5*8*alpha/(1-alpha) < Q(1,6)
    assert 840*alpha/(1-alpha)+16*alpha/(1-16*alpha)<c/2
    assert 14*16**2<60**2
    assert 56*8**2<60**2
    # 2/sqrt(3)+1/sqrt(2)<2
    assert (4-Q(4,3)-Q(1,2))**2>Q(8,3)
    for b in [3**j for j in range(20)]:
        noise=(1-Q(1,b))/2
        assert noise+Q(1,2*b)==Q(1,2)
        assert (1+noise)/3==(1-Q(1,3*b))/2
    lap=[[1,-1,0],[-1,2,-1],[0,-1,1]]
    for val,col in [(0,[1,1,1]),(1,[1,0,-1]),(3,[1,-2,1])]:
        assert mul(lap,tr([col]))==tr([scale([col],val)[0]])


def path(u):
    return [i*(1 if t==2 else -1) for i,t in enumerate(u,1) if t!=1]


def strips():
    maxima=[0]*4
    for u in product(range(3),repeat=4):
        assert len(path(u))+4<=8
        for axis in range(4):
            if u[axis]==2:
                continue
            v=list(u)
            v[axis]+=1
            word=path(u)+[axis+1]
            j=len(word)-1
            count=0
            while j>0 and abs(word[j-1])>axis+1:
                word[j-1],word[j]=word[j],word[j-1]
                j-=1
                count+=1
            if j and word[j-1]==-word[j]:
                del word[j-1:j+1]
            assert word==path(v)
            maxima[axis]=max(maxima[axis],count)
    assert maxima==[3,2,1,0]


def derivative_sign():
    # Variables in increasing order chi1,chi2,lambda1,lambda2.
    # Expand the ordered product, then integrate the two lambdas.
    def integral(row):
        out={}
        for x,y in product((0,1),repeat=2):
            seq=[2*x,1+2*y]+row
            if len(set(seq))!=len(seq) or not {2,3}<=set(seq):
                continue
            n=sum(i>j for k,i in enumerate(seq) for j in seq[k+1:])
            out[tuple(sorted(set(seq)-{2,3}))]=(-1)**(n+x+y)
        return out
    assert integral([])=={():1}
    moments=[integral([i+2]) for i in range(2)]
    assert moments==[{(0,):1},{(1,):1}]
    assert -2*integral([])[()]==-sum(v[(k,)] for k,v in enumerate(moments))


def exact_schur():
    # Two real color slots, a rational rotated rank-one mean, all four spin slots.
    # Scale chi by sqrt(3) to make the block parameter one in this example.
    j=[[0,1],[-1,0]]
    c=block(scale(j,-1),scale(j,0),scale(j,0),j)
    cc=kron(c,ident(2))
    q=kron(ident(4),[[Q(3,5),Q(4,5)]])
    assert mul(q,tr(q))==ident(4)
    for m in (0,Q(1,3),1):
        # Diagonal massless color 1 is a zero mode of the full physical operator.
        d=kron(ident(4),[[m,0],[0,1]])
        p=mul(tr(q),q)
        l=add(d,p)
        inv=scale([[Q(41,25),Q(-12,25)],[Q(-12,25),m+Q(9,25)]],
                  1/(m*Q(41,25)+Q(9,25)))
        g=kron(ident(4),inv)
        assert mul(l,g)==ident(8)
        a=mul(c,add(ident(4),scale(mul(q,g,tr(q)),-1)))
        mean=mul(g,tr(q))
        joint=block(mul(cc,l),scale(mul(cc,tr(q)),-1),scale(mul(c,q),-1),c)
        lift=block(ident(8),mean,scale(q,0),ident(4))
        diagonal=block(mul(cc,l),scale(tr(q),0),scale(q,0),a)
        assert mul(tr(lift),joint,lift)==diagonal
        assert pf(joint)==pf(c)*pf(mul(cc,d))==pf(mul(cc,l))*pf(a)
        if m==0:
            assert a==scale(c,0)
            assert mul(d,mean)==scale(mean,0)
            assert mul(q,mean)==ident(4)
        # Coefficients at every retained joint row, after testing the blocked fields.
        f=[row+[0]*4 for row in ident(8)[::2]]+[[0]*8+row for row in ident(4)]
        assert exterior(joint,f)==exterior(diagonal,mul(f,lift))
    s=mul(c,kron([[0,1],[1,0]],ident(2)))
    assert s==tr(s) and mul(s,s)==ident(4)
    assert mul(s,c,tr(s))==scale(c,-1)


if __name__=='__main__':
    constants()
    strips()
    derivative_sign()
    exact_schur()
    print('centered strips 3,2,1,0; coercivity 1/95; left divergence -2; joint Pfaffians passed')
