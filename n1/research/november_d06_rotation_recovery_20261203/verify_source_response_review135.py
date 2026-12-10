"""Independent finite checks for R135 capped source trace + fourth orbit replica proof.
Not an actual Wilson continuum / Gaussian observation / entropy proof.
All arithmetic below is exact; analytic estimates audited in the review note.
"""
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha1
from itertools import product
from random import Random
from collections import Counter
here=Path(__file__).resolve().parent
root=here.parent
pins={
 'r96_research/variance_endpoint_candidate.md':'fe2de8ad9142b770af4af3c92f6054351554e8e0',
 'r129_research/lift_score129.md':'ec18dd7a04a3f8b85bd7ddfa49902d8ba9eb8671',
 'd06_r87/actual_scalar_source_entropy.md':'ef917c7b875f30f4472b435d31505faea48424c1',
 'd06_r85/actual_noise_localization.md':'5bfded6d3b6d93a0eddba199b4398323e53ac015',
 'd06_r86/sparse_orbit_localization.md':'b5b5aa9f52cb3fc5ff15c431c7a3e720039d9a6a',
 'd06_r84/center_quotient_covariant_transport.md':'cf52da0f11cb1dcbb2e4d67114d0d55b6ec9bca9',
 'r134_research/collective134.md':'97ad7d945335f44be0571344c4142ff9559f9e96',
 'r134_research/clip_entropy134.md':'910b34a068585baa255d1135b4571d86ac7204f4',
 'r134_research/clipped_review134.md':'3d2afd859b6965f711ce96196d5779229464fe05',
 'r134_research/observation134.md':'85075931978ed840c8ded1a6905d6971b9dc17e0',
}
def blob(path):
    b=path.read_bytes()
    return sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
for rel,h in pins.items():
    name=Path(rel).name
    cand=[here/name,root/rel,root/'r134_leads/replay_repo/n1/research/november_d06_rotation_recovery_20261203'/name]
    if name=='variance_endpoint_candidate.md': cand.insert(0,here/'actual_variance_endpoint.md')
    assert any(x.is_file() and blob(x)==h for x in cand),rel
rng=Random(135912)
# Cap scalar dual and moment interpolation under genuine product counting/probability.
cap=inter=post=arith=layer=0
for B,c,X in product([F(1,3),F(2),F(5)], [F(1,20),F(1,2),F(1)], [F(i,19) for i in range(70)]):
    h=min(X/(2*B),c); v=h*X-B*h*h
    assert min(X*X/(4*B), c*X/2)<=v
    if X<=2*B*c: assert v==X*X/(4*B)
    else: assert v>=c*X/2
    cap+=1
for a,b in [(5,2),(7,3),(8,3),(11,4),(14,5),(29,10)]:
    p=F(a,b);theta=(p-2)/(p-1);bp=2*p/5+F(3,10)
    eta=theta+bp/(p-1)
    assert 0<theta<1 and theta+p*(1-theta)==2
    assert eta==(7*p/5-F(17,10))/(p-1)
    assert F(11,10)<eta<F(5,4)
    for _ in range(80):
        n=rng.randrange(2,13)
        # x=z^b so x^p=z^a exactly.
        z=[F(rng.randrange(0,15),13) for i in range(n)]
        w=[F(rng.randrange(1,10),17) for i in range(n)]
        cutoff=F(rng.randrange(0,10),17)
        z=[v if v**b>cutoff else F(0) for v in z]
        S1=sum(wi*zi**b for zi,wi in zip(z,w))
        S2=sum(wi*zi**(2*b) for zi,wi in zip(z,w))
        Sp=sum(wi*zi**a for zi,wi in zip(z,w))
        assert S2**(a-b)<=S1**(a-2*b)*Sp**b
        inter+=1
    arith+=3
# Exact posterior variance identities for arbitrary positive finite likelihood values.
for _ in range(420):
    n=rng.randrange(2,12)
    weights=[rng.randrange(1,20) for _ in range(n)]
    w=[F(k,sum(weights)) for k in weights]
    R=[F(rng.randrange(1,80),19) for _ in range(n)]
    q=[F(rng.randrange(-17,18),17) for _ in range(n)]  # |q|<=1
    r=sum(wi*Ri for wi,Ri in zip(w,R))
    X=sum(wi*(Ri-1)**2 for wi,Ri in zip(w,R))
    assert (r-1)**2<=X
    mu=sum(wi*qi for wi,qi in zip(w,q))
    delta=sum(wi*qi*Ri for wi,qi,Ri in zip(w,q,R))/r-mu
    assert (r*delta)**2<=4*X
    # log R<=R-1 and r log r>=r-1 (proved analytically) give this exact polynomial.
    assert sum(wi*Ri*(Ri-1) for wi,Ri in zip(w,R))-(r-1)==X
    post+=1
# Check discrete layer-cake version on an exact heavy-tail fixture.
for L in range(2,16):
    for K in [F(1,4),F(1),F(9,7)]:
        vals=[K*2**j for j in range(L+1)]
        w=[F(1,2**(j+1)) for j in range(L)]+[F(1,2**L)]
        assert sum(w)==1
        for k in range(L+1):
            u=vals[k]
            assert sum(wi for wi,vi in zip(w,vals) if vi>u)*u<=K
            # Truncated weak-(1,1) expectation pays no more than one K per dyadic interval.
            assert sum(wi*vi for wi,vi in zip(w,vals) if vi<=u)<=K*(k+1)
            layer+=1
for p in [F(5,2),F(8,3),F(14,5),F(29,10)]:
    bp=2*p/5+F(3,10); theta=(p-2)/(p-1)
    assert theta+bp/(p-1)>F(11,10)
    # high A_m tail and early endpoint arithmetic.
    assert -F(11,10)+F(1,3)==-F(23,30)
    assert (F(5,3)-1)/4==F(1,6)
    assert F(7,3)-4==-F(5,3)
    arith+=4
# Exact Haar quadrature through degree 4: 24-cell axes and half-corners.
points=[]
for i in range(4):
    for sg in [-1,1]:
        points.append(tuple(F(sg*(j==i)) for j in range(4)))
for signs in product([-1,1],repeat=4):
    points.append(tuple(F(s,2) for s in signs))
assert len(points)==24
mom=0
for degree in range(1,5):
    for ids in product(range(4),repeat=degree):
        count=Counter(ids)
        want=F(0)
        if all(v%2==0 for v in count.values()):
            if degree==2: want=F(1,4)
            elif degree==4: want=F(1,8) if len(count)==1 else F(1,24)
        vals=[]
        for p in points:
            prod=F(1)
            for i in ids: prod*=p[i]
            vals.append(prod)
        assert sum(vals)/24==want
        mom+=1
# Exact leafless / singleton restrictions and incidence budgets on tiny authentic square graph topologies.
# A barbell with two four-cycles and one bridge is admitted (leafless, not each edge cyclic).
graphs=[
 [(0,1),(1,2),(2,3),(3,0)],
 [(0,1),(1,2),(2,3),(3,0),(4,5),(5,6),(6,7),(7,4)],
 [(0,1),(1,2),(2,3),(3,0),(0,4),(4,5),(5,6),(6,0)],
 [(0,1),(1,2),(2,3),(3,0),(1,4),(4,5),(5,2)],
 [(0,1),(1,2),(2,3),(3,0),(4,5),(5,6),(6,7),(7,4),(0,4)],
 [(0,1),(1,2),(2,3),(3,0),(4,5),(5,6),(6,7),(7,4),(8,9),(9,10),(10,11),(11,8)],
]
def edges_in(mask,edges):
    return [i for i in range(len(edges)) if mask>>i&1]
def comps(mask,edges):
    remaining=set(edges_in(mask,edges))
    out=[]
    while remaining:
        todo=[remaining.pop()]; c=set(todo)
        for i in todo:
            hit=[j for j in remaining if set(edges[i])&set(edges[j])]
            remaining.difference_update(hit);todo.extend(hit);c.update(hit)
        out.append(sum(1<<i for i in c))
    return out
def leafless(mask,edges):
    deg=Counter(v for i in edges_in(mask,edges) for v in edges[i])
    return all(d>=2 for d in deg.values())
subsets=tuples=connected=multiple=comp_checks=0
for edges in graphs:
    L=[m for m in range(1,1<<len(edges)) if leafless(m,edges)]
    subsets+=len(L)
    for tup in product(L,repeat=4):
        occ=[sum(m>>i&1 for m in tup) for i in range(len(edges))]
        if 1 in occ: continue # exactly killed by output Haar
        tuples+=1
        union=tup[0]|tup[1]|tup[2]|tup[3]
        cc=comps(union,edges); total=sum(occ)
        assert total>=16 and total>=2*union.bit_count()
        assert leafless(union,edges)
        if len(cc)==1:
            connected+=1; assert total>=16
        else:
            multiple+=1
            assert total>=8*len(cc)
        for c in cc:
            assert c.bit_count()>=4
            assert sum((m&c).bit_count() for m in tup)>=8
            assert sum(bool(m&c) for m in tup)>=2
            assert all(not(m&c) or (leafless(m&c,edges) and (m&c).bit_count()>=4) for m in tup)
            comp_checks+=1
# Gaussian radial moment + exp integrability is analytic; no finite sampling claim.
print(f'PASS {len(pins)} authentic source pins, {cap} cap dual fixtures, {inter} exact weighted interpolation fixtures, {post} posterior polynomial bounds, {layer} layer-cake guards, {arith} rational exponents')
print(f'PASS {mom} exact S^3 Haar cubature moments, {subsets} leafless subsets, {tuples} non-singleton four-replica configurations ({connected} connected, {multiple} multi-component), {comp_checks} component incidence guards')
