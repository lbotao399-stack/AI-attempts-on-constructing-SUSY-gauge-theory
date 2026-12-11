"""Exact finite arithmetic and immutable pins for the actual split-current argument."""
from fractions import Fraction as Q
from hashlib import sha1
from itertools import product
from pathlib import Path
here=Path(__file__).resolve().parent
scope='n1/research/november_d06_rotation_recovery_20261203'
src=here.parent/'r140_leads'/'replay_repo'/scope
pins={
'hodge141.md':'eea11f616385cf6e5717621754a39960232c3547',
'hodge140.md':'14ef665f9fa9043de0063f0fdf6adea6184abf99',
'hodge139.md':'7951a9720f66e1c92a2437038609ba90fe35262b',
'shell138.md':'6bf754a651082b9ff57b44d850b4f1259549b767',
'collective134.md':'97ad7d945335f44be0571344c4142ff9559f9e96',
'clip_entropy134.md':'910b34a068585baa255d1135b4571d86ac7204f4',
'mass_selected_variance.md':'6e375e82bda22bd6461ccc709a09c4aae4006424'}
for p,h in pins.items():
    b=next(q for q in (here/p,src/p) if q.is_file()).read_bytes()
    assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h

# Compute the actual integrals of polynomial*exponential on each positive
# spectral atom by exact antidifferentiation coefficients of P(u)e^(-2λu).
def tail_primitive(pol,decay):
    anti=[Q(0)]*len(pol)
    for k in range(len(pol)-1,-1,-1):
        anti[k]=((k+1)*anti[k+1] if k+1<len(pol) else Q(0))/decay-pol[k]/decay
    assert all((k+1)*anti[k+1]-decay*anti[k]==pol[k] for k in range(len(pol)-1))
    assert -decay*anti[-1]==pol[-1]
    return -anti[0] # exponential decays at infinity
nt=0
for weights,bands in product([(Q(1,3),Q(7,4)),(Q(0),Q(11,7)),(Q(41),Q(1,22))],
                              [(Q(1,7),Q(200)),(Q(1,500),Q(3,4)),(Q(1,11),Q(1,4))]):
    S=sum(weights);D=sum(m*l for m,l in zip(weights,bands))
    b0=sum(tail_primitive([m*l],2*l) for m,l in zip(weights,bands))
    b1u=sum(tail_primitive([0,m*l*l],2*l) for m,l in zip(weights,bands))
    b1=sum(tail_primitive([m*l*l],2*l) for m,l in zip(weights,bands))
    assert b0==S/2 and b1u==S/4 and b1==D/2
    nt+=3

# Split clock algebra and actual beta/N exponents from the analytic proof.
np=0
for a,r,R,L,B,X,M,N in product([Q(1,9),Q(1,3)],[Q(8),Q(5,2)],[Q(4),Q(19)],
                               [1,3],[2,7],[4,5],[Q(1,2),Q(3,7)],[16,25]):
    t=r*r/(B*R*R*X)
    assert (a*a*R**4*L**3)**2*t**3==(a*a*r**3)**2*R**2*L**6/(B*X)**3
    assert a*a*R**5*L**4*t*t*M/N==(a*a*r**4/N)*R*L**4*M/(B*X)**2
    np+=2
for eta in [Q(1,500),Q(2,27),Q(1,4)]:
    lead=-Q(15,32)-3*eta+2-3
    assert lead==-Q(47,32)-3*eta
    assert lead+Q(15,16)+Q(1,2)==-Q(1,32)-3*eta<0
    assert lead+Q(15,16)==-Q(17,32)-3*eta<0
    assert lead+Q(15,32)==-1-3*eta<0
    for p in [Q(1),Q(1,2)]:
        assert Q(2,3)*p-1<=-Q(1,3)
        np+=1

# Explicit selected n=2 quartic Taylor roster, AFTER R141 author, reviewer
# improvement for two first vertices with at least one bare endpoint,
# and this addendum's unequal odd-order pair.
roster=[(l,b,j,k) for l,b,j,k in product(range(5),range(5),range(1,5),range(1,5)) if l+b+j+k==4]
oldpaid=lambda l,b,j,k:j==k==1 and (l==0 or b==0)
newpaid=lambda l,b,j,k:l==b==0 and (j,k) in [(1,3),(3,1)]
unpaid=set(q for q in roster if not(oldpaid(*q) or newpaid(*q)))
assert unpaid=={(1,1,1,1),(0,1,1,2),(0,1,2,1),(1,0,1,2),(1,0,2,1),(0,0,2,2)}
print(f'actual_pins={len(pins)} spectral_atom_moment_identities={nt} '
      f'scaling_guards={np} selected_n2_total={len(roster)} new_paid=2 unpaid={sorted(unpaid)}')
