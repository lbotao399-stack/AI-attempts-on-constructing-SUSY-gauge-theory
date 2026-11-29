from fractions import Fraction as Q
from itertools import product, combinations

# Six zero momentum orbitals (two spin × adjoint color), and one selected
# nonzero momentum spin-color triplet. One hole plus one particle forms δ.
zero = tuple(range(6))
plus = range(6,9)
spin_holes = range(3)

def multiply(a, indices, create):
    take = (a in indices)
    if take == create:
        return None, 0
    return (tuple(sorted((*indices,a))) if create else tuple(k for k in indices if k!=a),
            (-1)**sum(k<a for k in indices))

def move(v, dest, src):
    out = {}
    for seq,w in v.items():
        a,m = multiply(src,seq,False)
        if m:
            b,n = multiply(dest,a,True)
            if n:
                out[b]=out.get(b,0)+w*m*n
    return {k:v for k,v in out.items() if v}

singlet={}
for c in spin_holes:
    a,s=multiply(c,zero,False)
    b,t=multiply(6+c,a,True)
    singlet[b]=s*t
assert len(singlet)==3 and sum(x*x for x in singlet.values())==3
for i,j in combinations(range(3),2):
    tangent={}
    for base in (0,3,6):
        for dest,src,sign in ((i,j,1),(j,i,-1)):
            for k,w in move(singlet,base+dest,base+src).items():
                tangent[k]=tangent.get(k,0)+sign*w
    assert all(w==0 for w in tangent.values())
print('3 exact total color generators annihilate 6-particle singlet')

modes=[(0,0,0)] + [b for b in product(range(2),repeat=3) if b!=(0,0,0)]
assert modes[1]!=(0,0,0)
for kappa,label in ((Q(1,8),'below'),(Q(1,6),'at'),(Q(1,5),'above')):
    beta=[1-2*kappa*sum((-1)**j for j in mom) for mom in modes for _ in range(6)]
    vals=set()
    for vec in singlet:
        v=(2*kappa)**len(vec)
        for i,b in enumerate(beta):
            if i not in vec:
                v*=b
        vals.add(v)
    v,=vals
    assert (v>0 if label=='below' else v==0 if label=='at' else v<0)
    print(label, 'occupancy matrix sign', (v>0)-(v<0), 'zero momentum b:', beta[0])
print('all finite controls exact; no samples or background inverse')
