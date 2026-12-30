#!/usr/bin/env python3
"""Finite exact replay for the all-depth source-transport proof.

Only Fraction/integer arithmetic is used. The finite tests are not an interacting
gauge-integral or a uniform RG admission theorem.
"""
from fractions import Fraction as F
from itertools import product, permutations, combinations
from functools import lru_cache
from pathlib import Path
import argparse
import hashlib
import json

COUNTS = {}
def check(name, condition):
    if not condition:
        raise AssertionError(name)
    COUNTS[name] = COUNTS.get(name, 0) + 1

def zero(n=3):
    return tuple(tuple(F(0) for _ in range(n)) for _ in range(n))
def identity(n=3):
    return tuple(tuple(F(i == j) for j in range(n)) for i in range(n))
def add(a,b):
    return tuple(tuple(x+y for x,y in zip(r,s)) for r,s in zip(a,b))
def sub(a,b):
    return tuple(tuple(x-y for x,y in zip(r,s)) for r,s in zip(a,b))
def scale(q,a):
    return tuple(tuple(q*x for x in r) for r in a)
def transpose(a):
    return tuple(zip(*a))
def mul(a,b):
    bt=transpose(b)
    return tuple(tuple(sum((x*y for x,y in zip(r,s)),F(0)) for s in bt) for r in a)
def power(a,n):
    z=identity(len(a))
    while n:
        if n%2: z=mul(z,a)
        a=mul(a,a)
        n//=2
    return z
def det(a):
    if len(a)==0: return F(1)
    return sum(((-1)**j*a[0][j]*det(tuple(tuple(r[k] for k in range(len(a)) if k!=j) for r in a[1:])) for j in range(len(a))),F(0))
def psd(a):
    if a!=transpose(a): return False
    for n in range(1,len(a)+1):
        for ix in combinations(range(len(a)),n):
            if det(tuple(tuple(a[i][j] for j in ix) for i in ix))<0:
                return False
    return True

def digits(y,b):
    ans=[]
    for _ in range(b):
        d=(y+1)%3-1
        ans.append(d)
        y=(y-d)//3
    if y: raise AssertionError("balanced ternary outside cell")
    return ans

def moments(b):
    L=3**b
    ys=range(-(L-1)//2,(L-1)//2+1)
    ns=[sum(3**j*abs(d) for j,d in enumerate(digits(y,b))) for y in ys]
    result=(
        sum(ns,F(0))/L,
        sum((n*n for n in ns),F(0))/L,
        sum((abs(y) for y in ys),F(0))/L,
        sum((y*y for y in ys),F(0))/L,
        sum((n*abs(y) for n,y in zip(ns,ys)),F(0))/L,
    )
    exact=(F(L-1,3),F(5*L*L-8*L+3,36),F(L*L-1,4*L),
           F(L*L-1,12),F(16*L**3-13*L*L-3,156*L))
    check("balanced_ternary_moments",result==exact)
    a,b2,c,d2,e=result
    rms=(6*b2*b2+24*b2*a*a+6*a**4+
         6*d2*d2+24*d2*c*c+6*c**4+
         12*e*e+48*e*a*c+12*a*a*c*c)/4
    check("rms_uniform_constant",rms<=F(800233,2336256)*L**4<F(9,25)*L**4)
    kappa=F(73,81*L)*(F(L**5-243,242)-F(L**4-81,80))
    recurrence=sum((F(146,81)*F(1,3**(b-j))*F(1-F(1,3**j),2)*9**(2*j) for j in range(1,b)),F(0))
    check("contact_geometric_sum",kappa==recurrence and kappa<=F(L**4,256))
    if L==9: check("prior_two_stage_contact",kappa==F(146,9))
    if L==3: check("one_stage_contact",kappa==0)
    return rms

def rotation(axis,n):
    # The exact adjoint rotation of the rational unit quaternion
    # ((n^2-1)/(n^2+1), (2n)/(n^2+1) e_axis).
    c=F(n*n-1,n*n+1)
    s=F(2*n,n*n+1)
    check("rational_unit_quaternion",c*c+s*s==1)
    co=c*c-s*s
    si=2*c*s
    if axis==0:
        r=((F(1),F(0),F(0)),(F(0),co,-si),(F(0),si,co))
    else:
        r=((co,F(0),si),(F(0),F(1),F(0)),(-si,F(0),co))
    check("adjoint_orthogonality",mul(r,transpose(r))==identity() and det(r)==1)
    return r

def fixture(n,bmax):
    A,B=rotation(0,n),rotation(1,n+1)
    check("genuinely_noncommuting",mul(A,B)!=mul(B,A))
    @lru_cache(None)
    def direct(x,y):
        if x==0 and y==0: return identity()
        ax,ay=abs(x),abs(y)
        ans=zero()
        if x:
            ans=add(ans,scale(F(ax,ax+ay),mul(A if x>0 else transpose(A),direct(x-(1 if x>0 else -1),y))))
        if y:
            ans=add(ans,scale(F(ay,ax+ay),mul(B if y>0 else transpose(B),direct(x,y-(1 if y>0 else -1)))))
        return ans
    @lru_cache(None)
    def local(j,x,y):
        a=power(A,3**j)
        z=power(B,3**j)
        if x<0:a=transpose(a)
        if y<0:z=transpose(z)
        if not x:return z if y else identity()
        if not y:return a
        return scale(F(1,2),add(mul(a,z),mul(z,a)))
    def history(x,y,b):
        dx,dy=digits(x,b),digits(y,b)
        v=identity()
        for j in reversed(range(b)):
            v=mul(v,local(j,dx[j],dy[j]))
        return v
    old=zero()
    for b in range(1,bmax+1):
        L=3**b
        j=b-1
        row=zero()
        for x,y in product((-1,0,1),repeat=2):
            q=local(j,x,y)
            row=add(row,scale(F(1,9),mul(mul(q,old),transpose(q))))
        contact=add(scale(F(1,3),identity()),scale(F(1,3),row))
        cflat=F(1-F(1,L),2)
        deficit=sub(scale(cflat,identity()),contact)
        check("complete_contact_positive",psd(deficit) and psd(sub(contact,scale(F(1,3),identity()))))
        # The other two coordinate transports are identity. Their L^2
        # multiplicity is retained in the exact four-dimensional row sum.
        err=zero()
        changed=0
        h=(L-1)//2
        for x,y in product(range(-h,h+1),repeat=2):
            difference=sub(history(x,y,b),direct(x,y))
            if difference!=zero():changed+=1
            err=add(err,scale(F(1,L**3),mul(difference,transpose(difference))))
        delta=F(32,n*(n+1))
        if n>=1000:
            check("noncommuting_small_tube",L*L*delta<=F(1,16))
        check("noncommuting_mean_bound",psd(sub(scale(F(9,25)*L**3*delta**2,identity()),err)))
        check("noncommuting_contact_bound",psd(sub(scale(F(L**4,256)*delta**2,identity()),deficit)))
        check("comparison_is_nontrivial",b==1 or changed>0)
        if b==1:check("one_stage_same_dictionary",err==zero() and deficit==zero())
        for t in (F(0),F(1,5),F(1,2),F(4,5),F(1)):
            last=add(scale(F(1,3),identity()),scale(1-t,deficit))
            resulting=add(scale(F(1,3),row),last)
            expected=add(scale(cflat,identity()),scale(-t,deficit))
            check("positive_last_pin_interpolation",resulting==expected and psd(sub(last,scale(F(1,3),identity()))) and psd(sub(scale(cflat,identity()),last)))
        old=contact

def inversion_counts():
    moments=[F(0),F(0),F(1,2),F(19,6),F(67,6)]
    for p in range(5):
        perms=list(permutations(range(p)))
        total=0
        for a,b in product(perms,repeat=2):
            order={x:i for i,x in enumerate(b)}
            inv=sum(order[a[i]]>order[a[j]] for i in range(p) for j in range(i+1,p))
            total+=inv*inv
        check("relative_permutation_moment",F(total,len(perms)**2)==moments[p])
    check("contact_variance_constant",sum((w*t for w,t in zip((1,8,24,32,16),moments)),F(0))/162==F(146,81))

def stochastic_prices():
    cycle=((F(0),F(0),F(1)),(F(1),F(0),F(0)),(F(0),F(1),F(0)))
    flip=((F(1),F(0),F(0)),(F(0),F(-1),F(0)),(F(0),F(0),F(-1)))
    other=mul(mul(flip,cycle),flip)
    check("coarse_flat_does_not_admit_fine",power(cycle,3)==identity() and power(other,3)==identity() and mul(cycle,other)!=mul(other,cycle))
    for b in range(2,12):
        L=3**b
        delta=F(1,17*L*L)
        eta={j:F(1,(b-1)*29*9**(b-j)) for j in range(1,b)}
        epsilon=L*L*delta+4*sum((9**(b-j)*eta[j] for j in eta),F(0))
        chords=[delta]
        for j in range(1,b):
            chords.append(9*chords[-1]+4*eta[j])
            check("independent_history_curvature",chords[-1]<=epsilon*F(1,9**(b-j)))
        d=sum((F(146,81)*F(1,3**(b-j))*F(1-F(1,3**j),2)*chords[j]**2 for j in range(1,b)),F(0))
        check("independent_history_contact",d<=epsilon*epsilon/256)
        weighted=sum(((3**(b-j)-1)*eta[j] for j in eta),F(0))
        allowance=epsilon-L*L*delta
        # sqrt(2)/4 < 3/5; use a rational upper value 3/2 for sqrt(2).
        check("independent_history_mean",F(3,2)*weighted<=F(3,5)*allowance)
        check("square_root_constant",F(2,16)<F(9,25))
    check("admission_constants",73*256<81*242 and F(9,10)**2/3<F(3,5)**2)

def exterior_fixture():
    # Complete four-generator algebra; independent sign check of source
    # multiplication, including its top saturation coefficient.
    def pmul(a,b):
        out={}
        for i,x in a.items():
            for j,y in b.items():
                if i&j:continue
                flips=sum((j&((1<<k)-1)).bit_count() for k in range(4) if i>>k&1)
                out[i|j]=out.get(i|j,F(0))+(-1)**flips*x*y
        return {i:x for i,x in out.items() if x}
    def padd(a,b):
        out=dict(a)
        for i,x in b.items():out[i]=out.get(i,F(0))+x
        return {i:x for i,x in out.items() if x}
    def pexp(a):
        out={0:F(1)}
        term=out
        for n in range(1,5):
            term={i:x/n for i,x in pmul(term,a).items()}
            out=padd(out,term)
        return out
    for x,y,z in product((F(-2,3),F(1,5),F(7,11)),repeat=3):
        base={5:x,10:y,3:z}
        correction={5:y,6:z,3:x}
        full=pexp(padd(base,correction))
        factored=pmul(pexp(base),pexp(correction))
        check("all_four_generator_coefficients",all(full.get(i,F(0))==factored.get(i,F(0)) for i in range(16)))
        check("saturated_coefficient_retained",15 in full)

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--json",action="store_true")
    args=parser.parse_args()
    for b in range(1,8):moments(b)
    # Enumerate all 6,561 four-dimensional L=9 endpoints independently.
    total=F(0)
    for ys in product(range(-4,5),repeat=4):
        ns=[sum(3**j*abs(d) for j,d in enumerate(digits(y,2))) for y in ys]
        c=sum((ns[i]*ns[j]+abs(ys[i])*abs(ys[j]) for i in range(4) for j in range(i+1,4)),F(0))/2
        total+=c*c
    check("full_4d_endpoint_enumeration",total/9**4==moments(2))
    inversion_counts()
    stochastic_prices()
    exterior_fixture()
    fixture(7,3)
    fixture(11,2)
    fixture(1009,3)
    result={"status":"PASS","arithmetic":"integers and fractions.Fraction only",
            "assertions":sum(COUNTS.values()),"groups":COUNTS,
            "physical_interacting_gauge_integral_executed":False,
            "lean_executed":False,
            "scope":"finite replay; analytic all-depth argument is in macroblock_source_transport.md"}
    print(json.dumps(result,indent=2,sort_keys=True))
if __name__=="__main__":main()
