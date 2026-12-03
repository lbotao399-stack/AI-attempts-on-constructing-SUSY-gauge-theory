"""Exact layer counting, Ward trace and simple-root checks for uniform Cartan flux."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from check_ward_flux_orientation import reader, row_at


def area(x,y):
    return sum(x[i]*y[(i+1)%3]-y[i]*x[(i+1)%3] for i in range(3))


def potential(x,y):
    for _ in range(3):
        if (x,y) in (('000','000'),('100','000'),('100','010'),('110','010')):
            return 1
        x,y=x[1:]+x[:1],y[1:]+y[:1]
    return 0


def columns():
    states=list(product((0,1),repeat=3))
    for x,y,z in product(states,repeat=3):
        u,v,w=(''.join(map(str,bits)) for bits in (x,y,z))
        assert 2*area(y,z)+area(x,z)-2*sum(z) <= potential(v,w)-potential(u,v)
    print('All 512 edge inequalities passed.')


def profile(n,repeats):
    block=('100','100','010','010','001','001')*repeats
    bands=['000','000',*block]+['000']*(n//3-len(block)-2)
    assert len(bands)==n//3 and bands[-2:]==['000']*2
    return [int(bits[i]) for i in range(3) for bits in bands]


def check_word(n,repeats,a):
    bits=profile(n,repeats)
    k=sum(bits)
    w=[x+bits[i-1] for i,x in enumerate(bits)]
    electric=[1-x for x in w]
    t=n//3
    lags=(t-1,t,t+1)
    overlap=[sum(x*w[(i+h)%n] for i,x in enumerate(w)) for h in lags]
    assert overlap[0]==0 and overlap[2]==2*k-4
    X=[F(n-4*k+c,n) for c in overlap]
    # Direct centered spin traces, in unit magnetic and electric amplitudes.
    left,center,right=[row_at(h,n,a,electric,F(1)) for h in lags]
    c=center[:2]
    t1,t2,s1,s2=[(v-u)/2 for u,v in zip(left[2:],right[2:])]
    p=t1*s2-t2*s1
    delta=c[0]*t2-c[1]*t1
    f,b=[a**(j-1)/(1+a**n) for j in (t,n-t)]
    kappa=(a-1/a)/2
    h=(a*a+a**(2*t))/((1-a*a)*(1-a**(2*t)))
    p0=8*kappa*kappa*(f*f-b*b)
    assert p/p0==X[0]-h*(X[2]-X[0])
    assert delta-p/kappa==-4*X[1]*(X[2]-X[0])*b*f*(a+1/a)


def variable_magnetic():
    # Directly trace both endpoints before changing the two readout coordinates.
    n,t,a=36,12,F(8,9)
    e=[F((3*i+1)%7-2,7) for i in range(n)]
    mag=[F((i*i+2)%11+1,9) for i in range(n)]
    def correlation(v,h):
        return sum(x*v[(i+h)%n] for i,x in enumerate(v))/n
    def rows(h):
        f,b=[a**(j-1)/(1+a**n) for j in (h,n-h)]
        values=[F(0)]*6
        for i in range(n):
            j=(i+h)%n
            probe=[((0,1),e[i]),((1,2),mag[i])]
            marks=([((0,1),e[j]),((1,2),mag[j])],[((1,),e[j])],
                   [((1,),-e[j]),((0,1,2),mag[j])])
            for idx,mark in enumerate(marks):
                for projection in (0,1):
                    values[2*idx+projection]+=reader(mark,probe,b,f,projection)/n
        return values
    lo,mid,hi=[rows(h) for h in (t-1,t,t+1)]
    mix1,mix2,s1,s2=[(v-u)/2 for u,v in zip(lo[2:],hi[2:])]
    f,b=[a**(j-1)/(1+a**n) for j in (t,n-t)]
    def coefficients(v):
        low,high=correlation(v,t-1),correlation(v,t+1)
        return a*high-low/a,high/a-a*low
    ax,bx=coefficients(e)
    ay,by=coefficients(mag)
    x,y=correlation(e,t),correlation(mag,t)
    assert (mix1+mix2,mix1-mix2)==(-2*f*ax,-2*b*bx)
    assert (s1+s2+mix1+mix2,s1-s2+mix1-mix2)==(2*b*by,2*f*ay)
    assert (mid[0]+mid[1],mid[0]-mid[1])==(4*(b*y-f*x),4*(b*x-f*y))
    assert mix1*s2-mix2*s1==2*(f*f*ax*ay-b*b*bx*by)


def action_repair():
    # Rational points on the two unit circles encode alpha and gamma exactly.
    sa,ca = F(7,25),F(24,25)
    sg,cg = F(20,101),F(99,101)
    assert sa*sa+ca*ca==sg*sg+cg*cg==1
    for n in (36,39,57,72):
        t = n//3
        before = [sa]*n
        for j in (5,6,t+5):
            before[j] = -sa
        after = before.copy()
        after[0],after[1] = sa*cg+ca*sg,sa*cg-ca*sg
        assert 2*ca-(ca*cg-sa*sg)-(ca*cg+sa*sg)==2*ca*(1-cg)
        x,y = ([v+values[j-1] for j,v in enumerate(values)] for values in (before,after))
        for lag in (t-1,t,t+1):
            change = sum(y[i]*y[(i+lag)%n]-x[i]*x[(i+lag)%n] for i in range(n))/n
            assert change==16*sa**2*(cg-1)/n
    print('Two-layer action repair and twelve separated autocorrelations passed.')


if __name__=='__main__':
    action_repair()
    columns()
    variable_magnetic()
    for n,repeats in ((36,1),(39,1),(60,2),(99,4),(120,5)):
        for a in (F(1,2),F(9,10),F(2591,2592)):
            check_word(n,repeats,a)
    a=F(2591,2592)
    assert 2*(1-a*a)/(2-a*a)==F(10366,6723647)
    print('Fifteen original spin trace pairs, the mass-root residual and fixed cost passed.')
