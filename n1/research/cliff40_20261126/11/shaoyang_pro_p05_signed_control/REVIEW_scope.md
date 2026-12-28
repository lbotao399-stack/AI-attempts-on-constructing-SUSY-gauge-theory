# Independent AI review: the lower cost of the admitted ramp comparison

Reviewer: ChatGPT GPT-6 Astra Pro, `/root/negative_sector`; human operator Guo Shaoyang. Author reviewed: distinct agent `/root`. This is an independent AI mathematical scope review, not external human refereeing or formal verification. I did not author `scope_and_failed_routes.md`.

Reviewed SHA-256:

| File | SHA-256 |
|---|---|
| `scope_and_failed_routes.md` | `bad40f4c27217c9a7eb99130c82153072264740abec956ec7f5941446a527c4f` |
| `ramp_lift.md` (definitions used here) | `2161574f3afffef1cf09ad191daaae8cda7f63edf8ddd6d73cb7872051b9feb9` |

The inherited canonical Fock normalization was independently checked in `n1/research/stage35_followup_20261124/sources/signed_mass_transfer_boundary.md`, equations (1)–(6). The input main recorded in the reviewed note is `e071c72aa4c73ff5faa50a160e38365ca1f70cc9`.

## Verdict and exact scope

**Accept the displayed lower bound on the cost of this comparison method.** There is no unresolved mathematical objection to

\[
 N\log c_{\rm slice}\ge \frac{3a}{512}Vu^{5/2}
   >\frac{27}{8192}Vt^{5/2}\quad(t>0)
\]

under the stated admitted-ramp hypotheses. It is a lower bound on the uniform pointwise **multiplication comparison constant**, repeated once per time slice. It is not a lower bound on either the physical total variation or the ratio of auxiliary and physical partitions. A comparison performed after integration or after a more informative transfer/occupation analysis may avoid this cost; the note explicitly preserves that possibility.

The review requested two explicit qualifications, both incorporated in the reviewed bytes: `N>=3, V=N^4, c0>0`, and the continuity argument when the multiplication inequality is interpreted only Haar-almost everywhere. These remove a possible ambiguity about `u>=t` and the use of an identity field of zero single-point Haar measure.

## Proof audit

1. On identity spatial links, all original canonical one-particle modes are present. The eigenvalue is `w(n)=2 sum_i sin^2(pi n_i/N)`, with **six** modes for each spatial momentum: two canonical spin components and three adjoint colors. This is the one-Majorana Fock normalization, not twelve independent complex modes.
2. For `r=floor(N sqrt(u)/8)`, the cube contains `(2r+1)^3` distinct spatial momenta because `r<=N/8`. The sine bound gives `w<=6 pi^2 r^2/N^2<=u`. The rational sufficient comparison `6(22/7)^2<64` is valid. No temporal momentum or spin mode is removed; this is a single spatial-slice multiplication estimate.
3. For every selected low mode, `B=2(u-(1-a)w)_+>=2au` and `0<b=1-t+w<=1+u`. All other factors are at least one, because the lift is nonnegative. The empty-occupation middle Fock ratio is the product of **all** `1+B_j/b_j`, so keeping the low cube only yields a legitimate lower bound.
4. The actual common pairing factor is an exponential of a finite nilpotent pairing operator, hence invertible. For positive middle matrices, `L^*M_*L<=c L^*ML` is equivalent to `M_*<=cM`. Thus the least possible comparison constant is preserved exactly. This step uses invertibility, not unitary invariance; the pairing factor need not be unitary.
5. Both the ramp functional calculus and the finite positive generalized-eigenvalue maximum are continuous in the compact spatial links. The identity-field lower value therefore belongs to the essential supremum as well. A neighborhood, not the single identity point, justifies the Haar-a.e. formulation.
6. The logarithmic estimate uses `log(1+x)>=x/(1+x)` and `1+u+2au<=4`. Hence each selected low mode contributes at least `au/2`. The elementary floor inequality `2 floor(q)+1>=q` holds for every `q>=0`, including `q<1`, so no hidden large-volume threshold occurs.
7. Multiplying gives `N*6*(au/2)*(N sqrt(u)/8)^3=(3a/512)Vu^(5/2)`. The coefficient `27/8192` is exactly `(3/512)*(9/16)`. Since `a>9/16`, `c0>0`, and `u=t+c0/V>=t`, the strict lower bound for `t>0` follows. The proof holds even if the admitted pair `(a,c0)` depends on `N`.
8. For `t` comparable to `1/log N`, this method's cost tends to infinity as `N^4/(log N)^(5/2)`. This is a statement about the explicit proof procedure. The author does not turn it into a divergence theorem for physical observables or use independent negative cells, finite-box sampling, or the action of the negative witness to infer a physical probability.

## Exact CPU checks

Executed with `/tmp/shaoyang-susy-03-venv/bin/python`, SymPy 1.14.0:

```sh
/tmp/shaoyang-susy-03-venv/bin/python -I -B - <<'PY'
from fractions import Fraction as F
import sympy as s
assert 6*F(22,7)**2<64
count=0
for N in range(3,513):
    for v in [F(1,10**6),F(1,N),F(1,8),F(1,3),F(2,3),F(1)]:
        u=v*v
        q=N*v/8
        r=q.numerator//q.denominator
        assert 0<=r<=F(N,8) and 2*r+1<=N
        assert 2*r+1>=q
        assert 6*F(22,7)**2*F(r*r,N*N)<=u
        assert (2*r+1)**3>=q**3
        count+=1
checks=0
for a,c0 in [(F(4,7),F(49)),(F(3,5),F(13)),(F(2,3),F(8))]:
    assert a>F(9,16) and F(3,4)/a+1/c0<=F(4,3)
    for u in [F(1,10**6),F(1,256),F(1,3),F(1)]:
        assert 2*a*u/(1+u+2*a*u)>=a*u/2
        assert 3*a/512>F(27,8192)
        checks+=1
# Complete finite Fock algebra control, not a replacement spatial regulator.
n=4; dim=1<<n
def create(a):
    out=s.zeros(dim)
    for mask in range(dim):
        if not (mask>>a)&1:
            out[mask|(1<<a),mask]=(-1)**((mask&((1<<a)-1)).bit_count())
    return out
cs=[create(a) for a in range(n)]
K=s.Rational(1,3)*cs[0]*cs[1]+s.Rational(1,5)*cs[2]*cs[3]
assert K**3==s.zeros(dim)
L=s.eye(dim)+K+K*K/2
Li=s.eye(dim)-K+K*K/2
assert Li*L==s.eye(dim) and L.det()==1
R=s.Rational
a,t,u=R(2,3),R(1,8),R(1,4)
ws=[R(0),R(1,4),R(1,2),R(1)]
b=[1-t+w for w in ws]
B=[2*max(0,u-(1-a)*w) for w in ws]
pd=lambda xs:s.prod(xs)
ratios=[]; minus=[]; star=[]
for mask in range(dim):
    m=pd([b[j] for j in range(n) if not (mask>>j)&1])
    h=pd([b[j]+B[j] for j in range(n) if not (mask>>j)&1])
    minus.append(m); star.append(h); ratios.append(h/m)
c=pd([1+B[j]/b[j] for j in range(n)])
assert c==ratios[0]==max(ratios)
M=s.diag(*minus); Ms=s.diag(*star)
Fm=L.T*M*L; Fs=L.T*Ms*L
e=s.zeros(dim,1); e[0]=1
x=Li*e
assert x!=e
assert s.cancel((x.T*Fs*x)[0]/(x.T*Fm*x)[0])==c
print({'momentum_floor_cases':count,'admitted_log_constant_cases':checks,
       'occupation_sectors':dim,'congruence_witness_ratio':str(c),'status':'pass'})
PY
```

Observed output:

```text
{'momentum_floor_cases': 3060, 'admitted_log_constant_cases': 12, 'occupation_sectors': 16, 'congruence_witness_ratio': '185/81', 'status': 'pass'}
```

The floor checks are finite controls of the general analytic arithmetic above. The sixteen-sector calculation explicitly demonstrates a nonunitary, invertible pairing congruence with a vector attaining the empty-middle-sector ratio. It is not a sampled physical ensemble or an argument from a finite Fock toy to an infinite-volume theorem. No score, ownership, merge permission, or broader scientific status is changed by this review.
