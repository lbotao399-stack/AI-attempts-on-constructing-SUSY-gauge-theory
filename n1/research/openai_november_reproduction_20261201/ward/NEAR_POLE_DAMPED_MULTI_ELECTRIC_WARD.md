# True locally weighted multi-electric and double-Ward marks at the near pole

Use the original AP Wilson–Majorana transfer, its complete spins,
original Gauss projection and \(Z_m=\operatorname{Tr}T^N\),
with logarithmic stiffness and any vanishing real bare masses
(in particular \(m=-b/\beta\)). The additional weights below are
**actual specified bounded-order plaquette tests** on selected
original slices and slabs, not an absolute Pfaffian measure.
They are retained as part of the observable. The proof pays
arbitrarily high *weighted* angular moments, not unweighted
higher Casimir moments or full critical propagation.

## 1. Original electric insertion gives uniform angular smoothing

At a specified temporal plaquette on link e, write
\(Y=\beta(1-q)\). Multiplying that actual scalar kinetic
factor by \(e^{uY}\), \(0<u<1/96\), gives the central
relative operator on its electric \(d=2j+1\) label
\[
 D_u(d)=\lambda_d((1-u)\beta)/\lambda_d(\beta),
 \qquad \lambda_d(x)=2e^{-x}I_d(x)/x .
\]
This exact equality uses the original Wilson additive action
constant, not a proportional normalization of a kinetic kernel.
The #53 Bessel inequality in [the actual electric representation
law](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/work/27-october-ym-majorana/n1/research/october_ym_majorana_20261124/wilson/signed_window/signed_electric_representation_law.md)
states \(5/2+x\partial_x\log\lambda_d(x)\ge
x(\sqrt{1+((d+3/2)/x)^2}-1)\). Integrate the weaker lower
bound with d over \(x\in[(1-u)\beta,\beta]\); it gives
\[
 0<D_u(d)\le(1-u)^{-5/2}
 \exp[-u\beta(\sqrt{1+(d/\beta)^2}-1)]
 \le C_u e^{-c u\min(d^2/\beta,d)}.                     \tag{1}
\]
No large-volume statement is used in (1). On spin j the
self-adjoint normalized color angular generators have norm
at most j, and each commutes with this central D.
Therefore, for any fixed ordered \(r\) and fixed colors,
\[
 \big\|\beta^{-r/2}J_{a_1}\cdots J_{a_r}D_u^{\,\theta}\big\|
       \le C_{u,r,\theta},\qquad \theta>0 .
\]
For \(d>\beta\), use \(d^2/\beta\le d^2\) to absorb polynomial
factors in (1). No commutation between different J's is
assumed; the bound is for the actual ordered product.
Finitely many distinct electric links in a slab use commuting
central D's but each individual generator order is kept.

The positive native electric thermal probability converges for
\(d^2/\beta\) at these actual near-pole masses by the cited #53
law. On a compact set of that label the original Bessel Gaussian
asymptotic gives \(D_u\to(1-u)^{-3/2}
\exp[-u\,d^2/(2(1-u)\beta)]\), and (1) makes every fixed
polynomial times this weight uniformly negligible in the
scaled-label tail. Thus the **physical** one-link moments
converge for all k:
\[
 \omega_{\rm el}\!\left((C_e/\beta)^kD_u\right)
 \longrightarrow
 (1-u/2)^{-3/2}\,4^{-k}
 \frac{\Gamma(k+3/2)}{\Gamma(3/2)}
       \left(\frac{2(1-u)}{2-u}\right)^k .
\]
Here \(C_e=(d^2-1)/4\); the unweighted limiting \(d^2/\beta\)
is gamma with shape \(3/2\), scale 1. The true
same-\(Z_m\) weight \(\omega_{\rm el}(D_u)\) has a strict
nonzero limit \((1-u/2)^{-3/2}\); a positive weighted vacuum
state can therefore be normalized by this measured number.
For a fixed finite set of different links on one slab the
joint extension follows from the #53 joint probability and
the product bounds (1). No independent-link factorization
is used.

## 2. Same-step joined kinetic contact and differentiation of a physical weight

Let \(x=(1-u)\beta\) for the particular marked convolution.
The exact Haar variation formula gives
\(D_a k_x=-xw_a k_x/2\) in the chosen left convention, and
the symmetric derivative
\(D_{(a}w_{b)}=q\delta_{ab}/2\) (opposite conventions have
the coherent endpoint signs included). Thus the joined
two-electric mark is its ordered second derivative plus
the actual \(q\,\delta_{ab}\) contact. Divide by \(g_N\) per
electric mark, or equivalently by the usual factor times
\(\sqrt\beta\) on the derivative side. The normalized
relative operator is a finite sum of
\((J_a J_b/\beta)D_u\) and the central \(q\)-contact
with fixed \(u\)-dependent coefficients, and likewise any
antisymmetric order keeps the true \([J_a,J_b]\) term.
For the contact itself use \(q k_x=(1+\partial_x)k_x\).
Its relative symbol is
\((1+\partial_x\log\lambda_d(x))D_u\), bounded by
\(C(1+d/x)D_u\) using \(I_d'/I_d=d/x+I_{d+1}/I_d\).
Its product with any fixed normalized generator power
is bounded by (1). More generally \(q^l k_x=(1+\partial_x)^l k_x\);
the Bessel neighbor derivative identity and adjacent ratio
bounds give a polynomial of degree at most l in \(1+d/x\).
All these finite kinetic contacts are bounded **actual**
relative operators at the intended mark.

For example for the ordered color-summed contact of the
two-electric kinetic calculation with common coefficient
\[
 R_\ell(x)=-\ell(\ell-1)/x^2+3I_{\ell+2}(x)/(x I_{\ell+1}(x)),
 \qquad d=\ell+1,
\]
the physical vacuum **weighted** normalized coefficient is
\[
 \frac{\omega_{\rm el}(\beta R_\ell(x)D_u)}
            {\omega_{\rm el}(D_u)}
 \longrightarrow \frac{3}{2-u}>0 .
\]
Indeed \(x=\beta(1-u)\), the ratio of adjacent Bessels tends
to 1 on compact scaled labels, and the weighted mean
\(d^2/\beta\) is \(3(1-u)/(2-u)\).
The identity is explicitly at this deformed kinetic plaquette
and uses β in the exterior normalization; it is not the
signed claim for an evolved current or a replacement of
the magnetic terms in the full Ward condition.

In the true two-arc Haar Ward identity, keep the derivative
of each inserted physical weight. Equivalently use stiffness
\(x_i=(1-u_i)\beta\) at each marked bounding step of a varied
open interval and original β on all other steps. Its exact
endpoint force for interval I is
\(E^x_{I,a}=x_Lw_{L,a}-x_Rw_{R,a}\).
Then \(D_I K'=-E_I^x K'/2\) and
\[
 \int K' E^x_{I,a}E^x_{J,b}H
  =2\int K'(D^J_b E^x_{I,a})H
     +4\int K'D^I_a D^J_b H .
\]
All scalar and linear quaternion contacts, including the
different \(x_L,x_R\) and internal color rotations in
the other arc, remain exact. The first term is not set
to zero by saying that the cutoff is outside the mark.
On the right are still the complete two gauge derivatives
of the spatial action, source transports and full
fermionic rest; no sign or cancellation of those terms
follows from (1).

## 3. Finite actual disjoint weighted insertions and marked normalization

At finitely many mutually disjoint native kinetic cuts,
choose one common damping test containing the union of
all kinetic/spatial leaves of the intended complete source.
Expand the original complete sources with that **same** test
on every term; do not choose different weights for different
terms in one source.
each of these damped normalized relative electric
operators can be paired with the original bounded
relative coherent maps. This includes the two-generator
\(B B\) products and the kinetic endpoint derivative
\(D(B)\) when used as these operators with its joined
q contact. At a spatial slice a literal force coefficient
has \(|D\log v|/\sqrt\beta\le C(1+Y_{\rm sp})^{1/2}\)
for a fixed set of incident plaquettes, using elementary
quaternion chords. The bounded spatial Fock derivative
and its fixed-order products are the actual native
ones. If the desired test also retains a specified
spatial weight \(e^{-vY_{\rm sp}}\), \(v>0\), all
these fixed powers and their actual differentiated
weight terms are bounded at that slice; the derivative
of the weight is recorded, not assumed absent.
The ordinary vacuum spatial weight has
\(\omega_T(e^{-vY_{\rm sp}})\ge e^{-v\omega_T(Y_{\rm sp})}>c_v\)
from the true signed near-pole first moment and the
positive spatial marginal. Gauge multiplication and
canonical source orders are otherwise unchanged.

Insert these actual bounded relative operators between
their native original transfer powers (including any
half steps from the exact polar correspondence). For
any fixed finite product, trace Hölder gives an absolute
bound by the product of their norms at the original
\(Z_m\). This proves uniform control of the specified
finite **weighted** disjoint words, including both
electric and magnetic fixed-support constituents when
their corresponding weights are retained. On a
particular reflected physical source state with actual
half amplitude \(Q\) and \(G=\|Q\|_2^2/Z_m>0\), a damped
kinetic contact on the unchanged midpoint obeys instead
\[
 |Z_m^{-1}\operatorname{Tr}(Q^\dagger
   [\text{damped relative contact}]Q)|\le C_u G .
\]
This is relative to the real evolved-source norm, not
a vacuum expectation or a second partition. Dividing
further by \(G_u=Z_m^{-1}\operatorname{Tr}(Q^\dagger D_u Q)\)
would require a lower comparison of \(G_u/G\) in that
actual source state, unlike the vacuum value above.
Nothing here removes the weights for a higher-degree
multi-electric word or supplies an original unweighted
double-Ward order \(1/N^2\) after subtracting its contacts.
The arbitrary whole-arc wall-weighted sum of repeated
spatial derivatives is also not a fixed finite set of
disjoint marks. No score claim.
