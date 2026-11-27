import json,math
from fractions import Fraction as F

def plan(N,ell,protected=(),offset=0):
    assert N%2==0 and 2<=ell<=N
    base={(offset+j)%N for j in range(0,N,ell)}
    I=sorted(base|set(protected))
    gaps=[(b-a)%N for a,b in zip(I,I[1:]+I[:1])]
    if len(I)==1:gaps=[N]
    E=set(range(N))-set(I); paths=[]; wrap=False
    while E:
        near=set([E.pop()]); todo=list(near)
        for t in todo:
            for n in ((t+1)%N,(t-1)%N):
                if n in E:E.remove(n);near.add(n);todo.append(n)
        paths.append(len(near));wrap |= {0,N-1}<=near
    assert len(base)==math.ceil(N/ell)
    assert max(gaps)<=ell and max(paths,default=0)<=ell-1
    port=[i for i in I if ((i+1)%N not in I or (i-1)%N not in I)]
    return dict(N=N,ell=ell,protected=sorted(set(protected)),retained=I,
        retained_fraction=str(F(len(I),N)),exterior_path_max=max(paths,default=0),
        exterior_internal_seam=wrap,port=port,port_full_hypercube_spin=12*N**3*len(port),
        external_floor_with_mass_bound=None)

def anchored(N,ell,mneg,cut):
    p=plan(N,ell,(cut-1,cut,cut+1))
    gov=F(2,ell*ell)-mneg
    assert gov>0
    Q=(0,cut-1,cut,cut+1); forced=set(Q)
    for a,b in zip(Q,Q[1:]+(N,)):
        forced.update(range(a+ell,b,ell))
    min_count=sum(math.ceil((b-a)/ell) for a,b in zip(Q,Q[1:]+(N,)))
    assert len(forced)==min_count
    p['minimum_retained']=sorted(forced)
    p['minimum_retained_fraction']=str(F(min_count,N))
    p['m_ge']=str(-mneg)
    p['external_floor_with_mass_bound']=str(gov)
    return p
N12=anchored(12,5,F(1,2592),6)
N24=anchored(24,6,F(1,2592),12)
N48=anchored(48,8,F(1,2592),24)
shift=plan(24,6,(),3); assert shift['exterior_internal_seam']
assert 24 in (len(N24['retained'])+len(set(range(24))-set(N24['retained'])),)
assert N24['retained']==[0,6,11,12,13,18]
# Rational envelope model, NOT an actual measured trajectory.
# Given certified logN/C >= H and |m_N| <= 1/H, ell=floor(sqrt H) works.
envelope=[]
for H in (4,9,16,64,100,400):
    ell=math.isqrt(H)
    assert F(2,ell*ell)-F(1,H)>=F(1,H)
    envelope.append(dict(H=H,ell=ell,guaranteed_gap=str(F(1,H))))
print(json.dumps(dict(status='PASS',scope='exact periodic index/mass inequalities, not solved U or physically matched trajectory',
    conditional_examples=[N12,N24,N48],shifted_seam_example=shift,abstract_running_envelope=envelope,
    no_norm_for_retained_signed_moments=True),indent=2))

