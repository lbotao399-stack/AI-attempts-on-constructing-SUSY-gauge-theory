"""Exact actual-source guards, SU(2) link derivatives, beta-series radial inverses. Standard library only."""
from fractions import Fraction as Q
from pathlib import Path
from hashlib import sha1
from itertools import product
from math import comb, factorial
here=Path(__file__).resolve().parent
scope=Path('n1/research/november_d06_rotation_recovery_20261203')
pins={'ward141.md':'39ee8a6a75d999ead31524edeff52e23edb398d1',
      'electric_clover_candidate114.md':'b225da5a1794616ac3e306167d042ed2cbebcaf9',
      'clip_entropy134.md':'910b34a068585baa255d1135b4571d86ac7204f4',
      'local_center_decoder_candidate.md':'fee7d7d66e272429b4f7a2557150679673f9e5ca',
      'local_center_decoder_six_addendum.md':'53ddfa58f3a6b9f34b19417ddf257e09ac2eb2ff',
      'ward_slow142.md':'101030f9bf6adcc7dce9a929df64f8cbfd9ba11a',
      'ward_locality_split142.md':'f50d2d14176a51ef8f130b0529c3809096e87ad4'}
dirs=[here]
for a in here.parents:
    if (a/scope).is_dir(): dirs.append(a/scope);break
else:
    ws=here.parent
    dirs += [ws/(f'r{i}_leads')/'replay_repo'/scope for i in (143,142,141)] + [ws/'r142_research']
for fn,h in pins.items():
    paths=[d/fn for d in dirs if (d/fn).is_file()]
    assert paths,(fn,dirs)
    assert any(sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h for b in (p.read_bytes() for p in paths)),fn
def dot(u,v):return sum(a*b for a,b in zip(u,v))
def mul(x,y):
    a,*v=x;b,*w=y
    return (a*b-dot(v,w),*(a*w[i]+b*v[i]+v[(i+1)%3]*w[(i+2)%3]-v[(i+2)%3]*w[(i+1)%3] for i in range(3)))
def adj(q):return (q[0],*[-t for t in q[1:]])
def neg(q):return tuple(-t for t in q)
one=(Q(1),Q(0),Q(0),Q(0))
gen=[tuple(Q(int(j==i+1),2) for j in range(4)) for i in range(3)]
def rational_q(k):
    v=[Q((k*k+2*i+1)%(11+2*i)-5,7+i) for i in range(3)]
    t=dot(v,v)
    return ((1-t)/(1+t),*(2*u/(1+t) for u in v))
def word(links):
    a=one
    for x in links:a=mul(a,x)
    return a
# A real shared stored link, positive or negative orientation, embedded anywhere in a four-step face.
def jet(links,j,sgn):
    out=[]; lap=0
    a=links[j];rows=links[:];rows[j]=a if sgn==1 else adj(a)
    for t in gen:
        tangent=mul(t,a) if sgn==1 else neg(mul(adj(a),t))
        second=mul(t,mul(t,a)) if sgn==1 else mul(mul(adj(a),t),t)
        buf=rows[:];buf[j]=tangent;out.append(word(buf)[0]);buf[j]=second;lap+=word(buf)[0]
    return word(rows)[0],out,lap
nface=0;nmixed=0
for seed in range(1,9):
    links=[rational_q(seed+13*k) for k in range(4)]
    for j,sgn in product(range(4),(-1,1)):
        c,g,lap=jet(links,j,sgn);g2=dot(g,g)
        assert g2==(1-c*c)/4 and lap==-3*c/4
        for d in (1,5,11):
            rr=[rational_q(seed+d+7*k) for k in range(4)];e=(j+1)%4;rr[e]=links[j]
            _,other,_=jet(rr,e,-sgn)
            beta=Q(10,3);a=Q(4,7)+c*c;ap=2*c; df=(Q(3,7),Q(-4,11),Q(1,6))
            comp=tuple(beta*u+v for u,v in zip(other,df))
            full=-ap*g2-a*lap-a*beta*g2-a*dot(g,comp)
            ref=(3*c*a-(1-c*c)*(ap+beta*a))/4
            assert ref==full+a*dot(g,comp)
            nmixed+=1
        nface+=1
# Invert the actual radial operator in Q[c][[beta]] for both native source profiles.
# Haar law of c on S^3: E c^(2n) = Catalan_n/4^n. No measured parameters or numerical integrals.
order=12
def mom(j):
    k=j//2
    return Q(0) if j%2 else Q(comb(2*k,k),(k+1)*4**k)
def plus(f,g,s=1):
    return {i:f.get(i,0)+s*g.get(i,0) for i in f.keys()|g.keys() if f.get(i,0)+s*g.get(i,0)}
def times1mc2(f):return plus(f,{i+2:t for i,t in f.items()},-1)
def L0(a):
    b={}
    for i,t in a.items():
        b=plus(b,{i+1:(i+3)*t/4})
        if i:b=plus(b,{i-1:-i*t/4})
    return b
def inv(f):
    out={};res=f.copy()
    while res and max(res)>0:
        k=max(res);term={k-1:4*res[k]/(k+2)}
        out=plus(out,term);res=plus(res,L0(term),-1)
    assert not res,res
    return out
checks=0
for f0,f1 in [({1:Q(-3,16)},{0:Q(1,32),2:Q(-1,32)}),({},{0:Q(-1,32),2:Q(1,32)})]:
    z=[mom(k)/factorial(k) for k in range(order+1)];m=[]; aa={}
    for k in range(order+1):
        numer=sum(v*mom(i+k)/factorial(k) for i,v in f0.items())
        if k:numer+=sum(v*mom(i+k-1)/factorial(k-1) for i,v in f1.items())
        mk=numer-sum(z[j]*m[k-j] for j in range(1,k+1));m.append(mk)
        dt=plus([f0,f1][k] if k<2 else {},{0:mk},-1)
        drift={i:t/4 for i,t in times1mc2(aa).items()}
        aa=inv(plus(dt,drift));assert plus(L0(aa),drift,-1)==dt
        checks+=1
print(f'OK: {len(pins)} immutable source blobs; {nface} SU(2) oriented link jets; {nmixed} two-face+adjoint-force Ward contractions; {checks} formal-beta radial ODE coefficients incl Wilson/Haar centering.')
# Enumerate the native 24 unoriented plaquettes at x, recording each of their two x-edges.
faces=[((i,a),(j,b)) for i in range(4) for j in range(i+1,4) for a,b in product((-1,1),repeat=2)]
assert len(faces)==24
pair={}
for p in faces:
    for e in p:
        qs=[q for q in faces if e in q]; assert len(qs)==6
        for q in qs:
            if q==p: continue
            key=tuple(sorted((p,q)))
            pair[key]=pair.get(key,Q(0))+Q(1,2)
assert len(pair)==120 and all(x==1 for x in pair.values())
mixed=[(p,q) for p,q in pair if ((p[0][0]==0)!=(q[0][0]==0))]
assert len(mixed)==48
for k,(p,q) in enumerate(mixed):
    cp,cq=Q(k-17,11),Q(31-k,5)
    electric=lambda f: f[0][0]==0
    a=lambda f,c:(-Q(1,8) if electric(f) else Q(1,8))-3*c/32
    assert (a(p,cp)+a(q,cq))/2== -3*(cp+cq)/64
print('OK: 24 clover faces, 240 ordered incidences, 120 unordered, 48 exact electric–magnetic interference cancellations.')
# Rational folded thermal kernels, exact normalized box-convolution endpoint weights at small support.
fold=lambda q,n,l:(1-q**l)**2*(q**l+q**(n-3*l))
thermal=0
for m,k,q in product((1,2,3),(2,3),(Q(3,4),Q(9,10),Q(39,40))):
    d=m*(k-1); l=16*m*k
    D=(sum(q**j for j in range(k))*sum(q**-j for j in range(k))/k**2)**m
    assert 1<=D<=q**-d
    for n in (4*l,4*l+6,5*l):
        assert fold(q,n,l)<=D*fold(q,n,l)<=8*fold(q,n,l//2)
        thermal+=1
print(f'OK: {thermal} exact folded native compact-smear/predecessor tests.')
