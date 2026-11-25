# Pure N=1 quantum-Q matching targets

The target is the perturbative local composite differential of pure
four-dimensional N=1 SU(2) SYM, using the existing untwisted
Wilson–Majorana regulator. The bb Ward probe in [README](README.md)
is a first test, not a substitute for this target. No adjoint matter
extension is required.

## What must match

- **Tree and single letters.** Match the physical chiral variation,
  including the gauge covariance and equation-of-motion convention.
  The chosen continuum pointwise prescription has no direct
  single-letter loop term. Do not demand an unrenormalized Wilson
  current be conserved at finite spacing.
- **One loop.** Match both the bb curvature–curvature contact and
  the b D_k c curvature–gluino contact, plus derivative jets.
  The physical gluino is the positive-jet letter D_k c, not the
  undifferentiated gauge ghost c. The cc pair is a null control for
  this direct contact in the twisted reference differential.
  In the non-gauge-fixed lattice test use transported covariant
  operators and separated spectators. Restore the total graded Ward
  action, rather than declaring all gluino amplitudes zero.
- **More letters and more loops.** In the continuum benchmark's
  cubic bcc description, the n-loop fan has n+1 spokes into the
  insertion (Li–Liu–Chang, Proposition 4.5) and lowers the b count
  by n (Proposition 4.9). Thus in that prescription Q_n with n>=2
  vanishes directly on every bilinear, even with derivatives. This
  does not say a lattice correlator or a transferred cohomology
  differential has no multi-loop terms. Next test the first allowed
  three-letter/two-loop sector, and use arity and b count as null
  controls. No nonzero Q2 on a particular invariant is assumed.

Sources: [Budzik–Kulp §3.2 and Appendix B, (95)–(98), (155)–(156)](https://arxiv.org/html/2512.07771);
[Li–Liu–Chang §§4–6](https://arxiv.org/pdf/2611.24160).
The holomorphic prescription supplies the reference target, not
a proof that the untwisted regulator realizes it.

## A two-channel derivative test

Take k=1 or 2. In the twisted jet convention write l_i^D = D_i c^D
and M_ABDE = sum_C f_ACD f_BCE. Suppressing the common overall
continuum normalization, the one-extra-jet b D_k c result has
the two ordered terms

    M_ABDE eps^{ij} [ (1/3) l_i^D D_k l_j^E
                      + (1/6) (D_k l_i^D) l_j^E ].

The ratios come from the first two simplex moments in (155);
the two weights cannot be inferred from the unshifted answer alone.
This is an identity for the reference jets. In physical variables
it specifies the bilinear jet symbol. Its non-Abelian completion
must follow the chosen transported normal-product prescription.

For SU(2), M_ABDE = delta_AB delta_DE - delta_AE delta_BD.
Contraction with delta_AB gives 2 delta_DE. Contraction with
f_ABK gives f_DEK. Write X_T = T_DE eps^{ij} l_i^D D_k l_j^E.
Exchanging the two odd slots shows that the derivative-on-the-left
term is +X_T if T is symmetric, and -X_T if T is antisymmetric.
The two reduced coefficients are therefore 1/2 and 1/6,
respectively, once the stated color factors are taken out.
In the singlet case X_T is half the total derivative of the
corresponding two-gluino bilinear. The adjoint projection retains
the derivative difference that the singlet cannot resolve.
It is not on its own gauge invariant: for a lattice probe close
it with a transported, spatially separated adjoint curvature
spectator, with its Ward variation independently accounted for.
This carries the extra color index without falsely treating
a single colored local insertion as an observable.

An acceptance test should distinguish those two projections with
the same source and current normalization, at nonexceptional
momenta. These rational ratios and null channels are targets,
not an extraction of a lattice loop coefficient. Neither a finite
operator redefinition nor a gauge-fixing/EOM term should be used
to fit a measured coefficient without a stated matching condition.

## Exact tensor and Grassmann replay (Python 3)

~~~python
from fractions import Fraction
from itertools import product

def eps(a,b,c):
    return ((b-a)*(c-a)*(c-b))//2

def tensor(a,b,d,e):
    return sum(eps(a,c,d)*eps(b,c,e) for c in range(3))

for a,b,d,e in product(range(3),repeat=4):
    assert tensor(a,b,d,e)==(a==b)*(d==e)-(a==e)*(b==d)
for k,d,e in product(range(3),repeat=3):
    assert sum(eps(a,b,k)*tensor(a,b,d,e) for a,b in product(range(3),repeat=2))==eps(d,e,k)

# Exact basis products: (color, dotted index, extra jet).
def product_dict(tensor,swap_jet=False):
    out={}
    for d,e,i,j in product(range(3),range(3),range(2),range(2)):
        coef=tensor(d,e)*(j-i)
        left,right=(d,i,int(swap_jet)),(e,j,int(not swap_jet))
        if left==right: continue
        key=tuple(sorted((left,right)))
        out[key]=out.get(key,0)+coef*(1 if left<right else -1)
    return {k:v for k,v in out.items() if v}
for k in range(3):
    for sign,T in [(1,lambda d,e: int(d==e)),(-1,lambda d,e: eps(d,e,k))]:
        X,Y=product_dict(T),product_dict(T,True)
        assert X and Y=={m:sign*v for m,v in X.items()}
        assert {m:Fraction(X[m],3)+Fraction(Y[m],6) for m in X}=={
            m:Fraction(3+sign-1,6)*v for m,v in X.items()}
print("Color tensor and independent singlet/adjoint Grassmann jet projections verified")
~~~
