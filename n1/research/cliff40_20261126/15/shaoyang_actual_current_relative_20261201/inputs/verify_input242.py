#!/usr/bin/env python3
"""Exact finite checks; no physical transfer spectrum is asserted."""
from fractions import Fraction as F
from pathlib import Path
import hashlib,json
P=Path(__file__).resolve().parent

def H(e,X,Y,t,N):
    return sum(e[i]**(t-2)*e[j]**(N-t-2)*X[i][j]*Y[i][j]
               for i in range(len(e)) for j in range(len(e))) / sum(v**N for v in e)
def Q(e,X,Y,t,N):
    return (H(e,X,Y,t-1,N)-H(e,X,Y,t+1,N))/2

def mat(a,b):
    return [[F(0),a,b],[a,F(0),F(0)],[b,F(0),F(0)]]
def combine(X,Y,c):
    return [[x+c*y for x,y in zip(rx,ry)] for rx,ry in zip(X,Y)]

groups={}
for row in json.loads((P/'sources.json').read_text()):
    assert hashlib.sha256((P/row['copy']).read_bytes()).hexdigest()==row['sha256']
groups['three_immutable_input_blobs']='PASS'
count=0
for t in [12,13,16]:
    N=3*t
    for x in [F(1,2),F(3,4),F(99,100),F(1)]:
        e=[F(1),x,F(2,3)]; X=mat(F(1),F(0))
        d=(1-x*x)/(2*x)*(1-x**t)/(1+x**t)
        assert Q(e,X,X,t,N)==d*H(e,X,X,t,N)
        count+=1
# complete nonorthogonal mixed marks: full sum, no discarded cross traces
N,t=36,12;e=[F(1),F(3,4),F(2,3)]
chi=mat(F(1),F(2));B=mat(F(3,2),F(-1,3));E=combine(chi,B,-1);S=combine(chi,B,F(-1,2))
R=Q(e,E,chi,t,N);G=Q(e,chi,chi,t,N);b=Q(e,B,B,t,N)
assert R==Q(e,S,S,t,N)-b/4==G-Q(e,chi,B,t,N)
L1=mat(F(1),F(1));L2=mat(F(2),F(-1,2));L=combine(L1,L2,1)
assert Q(e,L,L,t,N)==Q(e,L1,L1,t,N)+Q(e,L2,L2,t,N)+2*Q(e,L1,L2,t,N)
assert Q(e,L1,L2,t,N)!=0
assert Q(e,L,L,t,N)!=Q(e,L1,L1,t,N)+Q(e,L2,L2,t,N)
groups['paired_weights_shifted_square_mixed_legs']={'PASS':count+4}
# g=y^2, b=z^2. Exact rational minimization inequality in both branches.
checks=0
for z in [F(0),F(1,3),F(1),F(3)]:
    for y0 in [F(0),F(1,4),F(1),F(2)]:
        lower= -z*z/4 if y0<=z/2 else y0*y0-z*y0
        for j in range(41):
            y=y0+F(j,20)
            assert y*y-z*y>=lower
            checks+=1
        opt=max(y0,z/2)
        assert opt*opt-z*opt==lower
        if y0>z:
            assert lower>0
            assert 1-z/y0>0
groups['sharp_scalar_bound']={'PASS':checks,'scope':'finite rational instances; analytic proof in README'}
# Strict Gram and negative electric row with a full three-state odd source.
chi=mat(F(1),F(0));B=mat(F(5,4),F(1,10));E=combine(chi,B,-1)
G=Q(e,chi,chi,t,N);R=Q(e,E,chi,t,N)
a=Q(e,E,E,t,N);b=Q(e,B,B,t,N);c=Q(e,E,B,t,N)
assert a*b-c*c>0
assert R/G==F(-1,4)
groups['strict_gram_negative_row']={'PASS':True,'R_over_G':str(R/G)}
# Degenerate low-energy atom retained in a COMPLETE trace, parity (even,odd,odd).
e0=[F(1),F(1),F(3,4)]
fracs=[]
for z in [F(1,10),F(1,100),F(1,1000)]:
    chi=mat(F(1),z);band=mat(F(0),z)
    mu=H(e0,band,band,t,N)/H(e0,chi,chi,t,N)
    assert 0<mu<z*z
    assert Q(e0,chi,chi,t,N)==Q(e0,band,band,t,N)>0
    fracs.append(mu)
assert fracs[2]<fracs[1]<fracs[0]
groups['zero_gap_tail_counterexample']={'PASS':True,'last_midband_fraction':str(fracs[-1])}
# Scale absolute tails arbitrarily small without changing the relative row.
X=mat(F(1),F(0));scaled=mat(F(1,1000),F(0))
assert H(e,X,X,t,N)/10**6==H(e,scaled,scaled,t,N)
assert Q(e,X,X,t,N)/10**6==Q(e,scaled,scaled,t,N)
groups['absolute_tail_scale_failure']='PASS'
print(json.dumps({'groups':groups,'physical_Wilson_margin_proved':False,'formal_proof':False},indent=2))
