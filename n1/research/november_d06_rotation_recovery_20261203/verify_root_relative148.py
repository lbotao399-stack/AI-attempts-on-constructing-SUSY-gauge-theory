"""Exact reference and finite root-moment checks. Standard Python, no numerical sampling of Wilson law."""
from pathlib import Path
from fractions import Fraction as F
from hashlib import sha1
from itertools import product
from random import Random
from sys import argv
base = Path(argv[1]) if len(argv)>1 else Path(__file__).resolve().parents[1]
inputs = {
'clip_entropy134.md':'910b34a068585baa255d1135b4571d86ac7204f4',
'hodge139.md':'7951a9720f66e1c92a2437038609ba90fe35262b',
'mass_selected_variance.md':'6e375e82bda22bd6461ccc709a09c4aae4006424',
'actual_sobolev_r96_review.md':'2bd23678a515f096c9ea632c9e8154470646583c',
'hessian_curl146.md':'412644792fbfac8be6261f400ff0116c4184d62a',
'hodge_static142.md':'8c3c379bef44cd5e3f5e801d45583a260f5b7e80',
'gauss_ward143.md':'02b5344a0931e1bb2a03ae7ac0b8eaa5b5dffde4',
'hodge141.md':'eea11f616385cf6e5717621754a39960232c3547',
'vertical_traps144.md':'014188c5e228daeebf1a093f66a024f5c2c180b7',
'trap_inverse_filter144.md':'76cda2b4b8ca17a345885f74b41152d0899f986c',
'explicit_contact147.md':'945b64549efb7bda36b931f7402ac250882a6dc6',
'cartandef_contact147.md':'beec64242dcfc1059cb776c0877d11ff67c6a789'}
for fn,h in inputs.items():
    paths=[base/k/fn for k in ['.','n1/research/november_d06_rotation_recovery_20261203','r147_packet','r147_input/n1/research/november_d06_rotation_recovery_20261203','r146_packet','r129_leads/pins','r146_input/n1/research/november_d06_rotation_recovery_20261203','r142_leads/replay_repo/n1/research/november_d06_rotation_recovery_20261203']]
    p=next(p for p in [Path(__file__).resolve().parent/fn]+paths if p.is_file()); b=p.read_bytes()
    assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==h,fn
rng=Random(148)
N=32
lift=lambda d: (d+N//2)%N-N//2
wrap=ok=0
for x,y,z,zp in product(range(N),range(N),range(N),range(N)):
    c=lift(y-x)
    if abs(c)>2:continue
    a,b,r=lift(z-x),lift(zp-y),lift(zp-z)
    if r!=b-a+c:
        assert max(abs(a),abs(b))>=N/9
        wrap+=1
        continue
    assert 2*a*b==a*a+b*b-r*r+2*c*(b-a)+c*c
    ok+=1

# Exact finite two-species non-symmetric order-sensitive tests w/ independent left/right sources.
def mat(i,j):return F(rng.randrange(-7,8),rng.randrange(1,5))
def inner(l,j,r):
    return sum(l[u]*j[u][v]*r[v] for u,v in product(range(2),repeat=2))
A=lambda n: [mat(i,n) for i in range(2)]
for trial in range(144):
    x,y=rng.sample(range(-3,4),2); c=y-x
    w={z:A(z) for z in range(-3,4)}; wp={z:A(z) for z in range(-3,4)}
    J=[[mat(i,j) for j in range(2)] for i in range(2)]
    k=-F(c*c,2)
    raw=rel=end=cor=mid=direct=0
    for z,zp in product(w,wp):
        a=z-x;b=zp-y;r=zp-z;s=inner(w[z],J,wp[z])
        raw+=k*s*a*b
        end+=k*s*(a*a+b*b)/2
        rel-=k*s*r*r/2
        cor+=k*s*(c*(b-a)+F(c*c,2))
        am=a-F(c,2);bm=b+F(c,2)
        mid+=c*s*am*bm*bm/2
        direct+=c*s*(F(a*b*b,2)+F(2*a*b-b*b,4)*c+
                        F(a-2*b,8)*c*c-F(c**3,16))
    assert raw==end+rel+cor and mid==direct

dot=lambda a,b:sum(i*j for i,j in zip(a,b))
ds=list(product([-1,1],repeat=4))
for t in range(300):
    r=[rng.randint(-6,6) for _ in range(4)]
    l=[rng.randint(-6,6) for _ in range(4)]
    diag=F(sum(dot(d,r)**2*dot(d,l)**2 for d in ds),16)
    same=sum(a*a*b*b for a,b in zip(r,l))
    assert 4*same-diag==6*same-dot(r,r)*dot(l,l)-2*dot(r,l)**2
    assert sum(6*l[i]**2-dot(l,l)-2*l[i]**2 for i in range(4))==0
assert -9-F(15,32)+2+4+2+F(15,16)==-F(17,32)
assert -9-F(15,32)+F(1,2)+4+2+F(15,16)==-F(65,32)
# Exact discrete Fourier synthesis of congruence classes using i^k on C4.
for it in range(120):
    W=[[complex(rng.randrange(-4,5),rng.randrange(-4,5)) for x in range(4)] for z in range(4)]
    profile=[rng.randrange(-4,5) for v in range(4)]
    coeff=[sum(profile[v]*(1j)**((-k*v)%4) for v in range(4))/4 for k in range(4)]
    for x in range(4):
        wave=[sum((1j)**((k*(z-x))%4)*W[z][x] for z in range(4))/2 for k in range(4)]
        assert sum(a*b for a,b in zip(coeff,wave))==sum(profile[(z-x)%4]*W[z][x] for z in range(4))/2
assert -6-F(15,48)+2+F(1,3)==-F(191,48)
assert -6-F(15,48)+2+F(4,3)==-F(143,48)
assert -6-F(15,48)+2+F(15,16)==-F(27,8)
print('120 exact Fourier source-window syntheses; 3 smooth window clock exponent guards')
print(f'{len(inputs)} git blobs; {ok} exact unwrapped triples, {wrap} wrap-tail flags; 144 ordered two-slot reflected-independent bilinears; 300 four-direction shear/trace checks; 2 clocks. PASS')
