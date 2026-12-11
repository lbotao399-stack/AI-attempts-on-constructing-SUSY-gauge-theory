"""Independent exact unequal-alphabet stress test. No simulation or Wilson-limit inference."""
from fractions import Fraction as Q
from itertools import product, combinations
from hashlib import sha1
from pathlib import Path
from sys import argv
D=Path(argv[1]); files={D/'pf_star151.md':'a5b439eed4d333f04b443cf172765492fcc8580f', D/'pf_star_review151.md':'699cb42b573d79208090515f07bf5cf2d74a4588', D/'ward141.md':'39ee8a6a75d999ead31524edeff52e23edb398d1',Path(argv[2]):'f2f17d338387bba7ef075c905fcffe116fae9151'}
for p,hh in files.items():
    u=p.read_bytes(); assert sha1(b'blob '+str(len(u)).encode()+b'\0'+u).hexdigest()==hh
def law(w):
    s=Q(sum(w.values())); return {k:v/s for k,v in w.items()}
def mean(p,f):return sum(v*f(k) for k,v in p.items())
def tv(p,q): return sum(abs(p[k]-q[k]) for k in p)/2
def marg(w, proj):
    ret={}
    for k,v in w.items(): j=proj(k);ret[j]=ret.get(j,0)+v
    return ret
def cov(p,f,g): return mean(p,lambda x:f(x)*g(x))-mean(p,f)*mean(p,g)
def cond(p,i,k):return law({u[i]:v for u,v in p.items() if u[1-i]==k})
B=[range(3),range(2)]; cells=list(product(*B)); E=(0,1,2); F=(0,1)
def W(x,z,e,f):
    return ((300,300,400),(1,3,6))[z][x]* (7+e)*(3+2*f)*(41+(x+2*z)*e)*(31+(2*x-z)*f)*(57+e*f)
def fiber(e,f):return {(x,z):W(x,z,e,f) for x,z in cells}
def osc(k,i):return max(abs(k(a)-k(b)) for a,b in product(cells,repeat=2) if a[1-i]==b[1-i])
def resol(a,c,b):return ((b[0]+a*b[1])/(1-a*c),(c*b[0]+b[1])/(1-a*c))
# Finite likelihood-ratio tilt, whose own heatbath has exactly one perturbed row.
count=negative=0
for e,f in product(E,F):
    p=law(fiber(e,f)); q=law({k:v*(1+k[1]) for k,v in p.items()})
    a,c=[max(tv(cond(p,i,r),cond(p,i,s)) for r,s in combinations(B[1-i],2)) for i in range(2)]
    b=[max(tv(cond(p,i,s),cond(q,i,s)) for s in B[1-i]) for i in range(2)]
    assert b[0]==0 and b[1]>0 and 2*a*Q(4,3)<1 and 2*c*Q(4,3)<1
    d=resol(a,c,b); w=resol(c,a,b)
    for m in range(64):
        obs=lambda k: (m>>cells.index(k))&1
        delta=abs(mean(q,obs)-mean(p,obs)); n=[osc(obs,i) for i in range(2)]
        assert delta<=sum(n[i]*d[i] for i in range(2))
        negative+=int(delta>sum(n[i]*w[i] for i in range(2))); count+=1
    # Infinitesimal source tilt based on z. Exact block-kernel deriv. vs osc/4.
    G=lambda k: Q(k[1]); bdot=[Q(0),max(mean(cond(p,1,s),lambda z:z)*(1-mean(cond(p,1,s),lambda z:z)) for s in B[0])]
    assert bdot[1]<=Q(1,4)
    resp=resol(a,c,bdot)
    for m in range(64):
        obs=lambda k: (m>>cells.index(k))&1
        assert abs(cov(p,obs,G))<=sum(osc(obs,i)*resp[i] for i in range(2))
    # Mixed-source quotient with signed, explicitly exterior-dependent mark/contact.
assert negative>0
Z={(e,f):sum(fiber(e,f).values()) for e,f in product(E,F)}
for f in F:
    # Freeze f; reveal or forget the ternary e, keeping its nonuniform true marginal.
    joint=law({(x,z,e):W(x,z,e,f) for x,z,e in product(*B,E)})
    t=marg(joint,lambda k:k[2]); assert list(t.values())!=[Q(1,3)]*3
    A=lambda k: Q(3*k[0]-2*k[1]-k[2],5)
    C=lambda k: Q(2*k[1]+k[2],7)
    J=lambda k: Q(1+k[2]+k[0],11)
    U={};V={};mixed={}
    for e in E:
        p=law(fiber(e,f)); r=lambda k:A((*k,e)); s=lambda k:C((*k,e)); j=lambda k:J((*k,e))
        U[e]=mean(p,r);V[e]=mean(p,s);mixed[e]=cov(p,r,s)+mean(p,j)
    total=cov(joint,A,C)+mean(joint,J)
    assert total==mean(t,mixed.__getitem__)+cov(t,U.__getitem__,V.__getitem__)
    assert abs(cov(t,U.__getitem__,V.__getitem__)) <= (max(U.values())-min(U.values()))*(max(V.values())-min(V.values()))/4
    assert mean(t,U.__getitem__)==mean(joint,A)!=sum(U.values())/3
# Effective retained e-link: nonbinary normalized kernel with max/min unnormalized density ratio.
p,q=[law({e:Z[e,f] for e in E}) for f in F]
t=tv(p,q); rr=[Q(Z[e,1],Z[e,0]) for e in E]; R=max(rr)/min(rr)
# t <= tanh(log R/4) equivalently R (1-t)^2 >= (1+t)^2; tanh y <= y.
assert R>1 and 0<t<1 and R*(1-t)**2 >= (1+t)**2
print(f'PASS 4 pins, {count} finite normalized and {count} infinitesimal asymmetric Gibbs comparisons, {negative} countertests rejecting reversed transpose; 2 true reveal/forget mixed-contact decompositions; positive nonbinary retained TV after decimation.')
# Exact actual SU(2) fundamental group/plaquette signs on the Q8 subgroup,
# with beta=log(2): exp(beta Re(q)) rational. This is a discrete conditional
# fixture with a nonconstant center-blind positive adjoint reader/weight,
# NOT the large-N Wilson fermion measure.
n=4
links=list(product(range(n),range(n),range(2)))
def nxt(x,y,h):return ((x+(h==0))%n,(y+(h==1))%n)
def pl(x,y):
    return [((x,y,0),1),((*nxt(x,y,0),1),1),((*nxt(x,y,1),0),-1),((x,y,1),-1)]
ps=[pl(x,y) for x,y in product(range(n),repeat=2)]
qs=(-4,-3,-2,-1,1,2,3,4)
# Signed basis numbers for 1,i,j,k.
tab=((1,2,3,4),(2,-1,4,-3),(3,-4,-1,2),(4,3,-2,-1))
def mul(x,y):return (-1 if (x<0)!=(y<0) else 1)*tab[abs(x)-1][abs(y)-1]
def cs(orient,p):
    q=1
    for l,sgn in p:
        h=orient[l]; q=mul(q,(-h if sgn<0 and abs(h)!=1 else h))
    return int(q==1)-int(q==-1)
def add_sign(p,neg): return (-1)**sum(l in neg for l,_ in p)
def Wq(orient):
    return (1+abs(orient[(0,0,0)])+2*abs(orient[(0,0,1)]))*Q(2)**sum(cs(orient,p) for p in ps)
hold=((0,0,0),(0,0,1)); base={l:(1,2,3)[(3*l[0]+l[1]+2*l[2])%3] for l in links}
# Remote single-link defect, flat noncontractible center sheet, dense periodic
# coboundary not touching held links, its composition with remote defect, nearby flux.
remote={(2,2,1)}
sheet={l for l in links if l[2]==0 and l[0]==2}
ss={(2,1),(2,3),(3,0),(1,2)}
cob={l for l in links if (l[:2] in ss)!=(nxt(*l) in ss)}
probes=(remote,sheet,cob,cob^remote,{(0,1,0)})
for neg in probes:
    assert not set(hold)&neg
    altered={i for i,p in enumerate(ps) if add_sign(p,neg)<0}; active={i for i in altered if any(l in hold for l,_ in ps[i])}
    w0={};w1={}
    for pair in product(qs,repeat=2):
        o=dict(base);o.update(zip(hold,pair)); v={l:(-h if l in neg else h) for l,h in o.items()}
        assert all(cs(v,p)==add_sign(p,neg)*cs(o,p) for p in ps)
        w0[pair]=Wq(o);w1[pair]=Wq(v)
        assert w1[pair]/w0[pair] == Q(2)**(-2*sum(cs(o,ps[i]) for i in altered))
    if not active:
        assert law(w1)==law(w0)
        assert law(marg(w0,lambda xy:xy[1]))==law(marg(w1,lambda xy:xy[1]))
    else:
        assert law(w0)!=law(w1) # near center flux need not vanish.
print('PASS 320 exact SU(2) Q8-subgroup link pairs: all actual oriented plaquette sign relations; unchanged normalized union and retained law in four remote/flat cases; nearby sign-defect changed the law.')
