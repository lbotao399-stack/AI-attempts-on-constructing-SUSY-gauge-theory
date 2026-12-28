#!/usr/bin/env python3
"""Exact finite checks for thermal_obstruction.md; no Wilson integral."""
from fractions import Fraction as F
import json

def ident(n):
    return [[F(int(i == j)) for j in range(n)] for i in range(n)]

def transpose(a):
    return [list(x) for x in zip(*a)]

def mul(a, b):
    return [[sum((a[i][k] * b[k][j] for k in range(len(b))), F(0))
             for j in range(len(b[0]))] for i in range(len(a))]

def add(a, b, scale=F(1)):
    return [[x + scale*y for x, y in zip(ar, br)] for ar, br in zip(a, b)]

def scale(a, z):
    return [[z*x for x in row] for row in a]

def tr(a):
    return sum((a[i][i] for i in range(len(a))), F(0))

def diag(values):
    return [[v if i == j else F(0) for j in range(len(values))]
            for i, v in enumerate(values)]

def trace_word(*matrices):
    a = matrices[0]
    for b in matrices[1:]:
        a = mul(a, b)
    return tr(a)

def sources(a, c):
    zero = F(0)
    return ([[zero,zero,a,c],[zero,zero,-c,a],
             [a,-c,zero,zero],[c,a,zero,zero]],
            [[zero,zero,F(1),zero],[zero,zero,zero,F(1)],
             [F(1),zero,zero,zero],[zero,F(1),zero,zero]])

R = (F(1), F(1,4), F(1,2), F(1,8))
T = diag(R)
PI = diag((F(1), F(1), F(-1), F(-1)))

def mark(j):
    return mul(mul(T,j),T)

def power(p):
    assert p >= 0
    return diag(tuple(x**p for x in R))

def h(n, s, x, y):
    z = sum((r**n for r in R), F(0))
    return trace_word(power(s-2),transpose(mark(x)),
                      power(n-s-2),mark(y))/(n**3*z)

def q(n, t, x, y):
    return (h(n,t-1,x,y)-h(n,t+1,x,y))/2

def commutator(j):
    m=mark(j)
    return add(mul(T,m),mul(m,T),F(-1))

def comm_q(n, t, x, y, keep_second=True):
    cx,cy=commutator(x),commutator(y)
    z=sum((r**n for r in R),F(0))
    total=F(0)
    for k in range(t):
        total += trace_word(transpose(cx),power(2*t-3-k),cy,power(t-3+k))
        if keep_second:
            total += trace_word(transpose(cx),power(2*t-4-k),cy,power(t-2+k))
    return total/(4*n**3*z)

def rational(x):
    return str(x.numerator) if x.denominator==1 else f"{x.numerator}/{x.denominator}"

def one_case(t, name, a, c):
    n=3*t
    chi,b=sources(a,c)
    e=add(chi,b,F(-1))
    s=add(e,b,F(1,2))
    assert a*a+c*c==1
    assert chi==transpose(chi) and b==transpose(b)
    assert mul(chi,chi)==ident(4)==mul(b,b)
    zero=scale(ident(4),F(0))
    assert add(mul(PI,chi),mul(chi,PI))==zero
    assert add(mul(PI,b),mul(b,PI))==zero
    ratios=set()
    for source in (chi,b,e):
        for i in range(4):
            for j in range(4):
                if source[i][j]:
                    ratio=max(R[i],R[j])/min(R[i],R[j])
                    assert F(2)<=ratio<=F(8)
                    ratios.add(ratio)

    g=q(n,t,chi,chi)
    magnetic=q(n,t,b,b)
    cross=q(n,t,chi,b)
    mixed1=q(n,t,e,b)
    mixed2=q(n,t,b,e)
    electric=q(n,t,e,e)
    row=q(n,t,e,chi)
    current=h(n,t,chi,chi)
    assert current>0 and g>0 and magnetic>0
    assert row==electric+mixed1
    assert row==g-cross
    assert q(n,t,s,s)-magnetic/4==row
    assert g==electric+mixed1+mixed2+magnetic
    assert mixed1==mixed2 and mixed1 != 0
    # Negative controls retain the correct expression separately.
    assert electric+mixed1+magnetic != g
    assert comm_q(n,t,chi,chi,keep_second=False) != g
    for x,y in ((chi,chi),(b,b),(e,b),(b,e),(e,chi)):
        assert comm_q(n,t,x,y)==q(n,t,x,y)

    y=F(1,2)**t
    qn=F(3,4)*(y-y*y+y**7-y**8)
    qf=F(63,16)*(y**3-y**6)+F(3,4)*(y**4-y**5)
    hn=y+y*y+y**7+y**8
    hf=y**3+y**6+y**4+y**5
    d=n**3*sum((r**n for r in R),F(0))
    assert d*magnetic==qn
    assert d*g==a*a*qn+c*c*qf
    assert d*cross==a*qn
    assert d*current==a*a*hn+c*c*hf
    assert d*mixed1==(a-1)*qn
    gram=electric*magnetic-mixed1*mixed2
    assert gram>0 and gram*d*d==c*c*qn*qf
    ratio=qf/qn
    assert ratio==y*y*(21+25*y+21*y*y)/(4*(1+y**6))
    assert 5*y*y<ratio<6*y*y
    k=F(3,4)*(1-y)/(1+y)
    assert g>=k*current
    if name=="disjoint":
        assert row/g==1
        assert magnetic/g>F(1,6)/y**2
    elif name=="fixed":
        assert -F(2,3)<row/g<-F(1,2)
        assert magnetic>g
    else:
        assert row<0 and magnetic>g
    assert magnetic>k*current  # literal fixed-band test fails

    # Full direct-sum and four-output multiplicity, retaining every p.
    momentum_count=n**3
    output_count=4
    z=sum((r**n for r in R),F(0))
    full_z=momentum_count*z
    full_g=output_count*momentum_count*(d*g)/(n**3*full_z)
    full_b=output_count*momentum_count*(d*magnetic)/(n**3*full_z)
    assert full_g==output_count*g
    assert full_b/full_g==magnetic/g
    return {"t":t,"N":n,"case":name,"a":rational(a),"c":rational(c),
            "B_over_G":rational(magnetic/g),"R_over_G":rational(row/g),
            "B_over_g0_c2":rational(magnetic/(k*current)),
            "strict_gram":True,"both_ordered_mixed_terms":True,
            "complete_commutator_identity":True,
            "source_ratios":[rational(z) for z in sorted(ratios)],
            "all_momentum_blocks":momentum_count,"source_outputs":output_count}

def main():
    results=[]
    for t in (12,13,16,24):
        y=F(1,2)**t
        for name,a,c in (("disjoint",F(0),F(1)),
                         ("fixed",F(3,5),F(4,5)),
                         ("moving",2*y/(1+y*y),(1-y*y)/(1+y*y))):
            results.append(one_case(t,name,a,c))
    fixed=next(r for r in results if r["t"]==12 and r["case"]=="fixed")
    assert fixed["R_over_G"]=="-28334175246446470627334/42501321996598207578121"
    moving=next(r for r in results if r["t"]==12 and r["case"]=="moving")
    assert moving["R_over_G"]=="-79138691971612257285169985025/89475265018563178035956224"
    print(json.dumps({"status":"PASS","arithmetic":"fractions.Fraction",
      "scope":"auxiliary exact thermal matrices; no Wilson gauge integral or spectrum",
      "instances":len(results),"negative_controls":[
        "one-cut squares equal but propagated B/G exceeds one",
        "one ordered mixed term omitted changes G",
        "second commutator exterior pair omitted changes Q",
        "disjoint matching has large B/G yet positive R/G"],
      "results":results},indent=2,sort_keys=True))

if __name__=="__main__":
    main()
