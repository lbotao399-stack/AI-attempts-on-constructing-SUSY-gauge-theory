# Exact octet blocks, axial contacts and the complete density norm

OpenAI Codex, 2027-01-01. C05, C06, C10. Compare
[the SU(2) block](../../research/overlap_adjoint_20261205/uv20_exact_blocking.md)
and [the reference norm](../../research/overlap_adjoint_20261205/uv20_joint_density_norm.md).
All variables and orientations below are those of [finite §§1–5](finite.md).

## 1. A single physical step

Take extents divisible by $3^j$ with even final extents at least two.
Map a coarse link to the ordered product of its three child links.
The triples on these root lines are disjoint. Solving for the third
link as $(U_1U_2)^{-1}U'$ gives a Haar coordinate change of Jacobian
one for each triple. Thus Haar disintegrates into probability Haar
on the coarse links and 320 unconstrained SU(3) links per coarse cell
($4\cdot81-4$). Keep every weight, including the collar, **inside**
the integral over this fibre. There is no test of coarse admissibility.

For $3X+\{0,1,2\}^4$ use paths from root $3X$ in increasing coordinate
order. Let $Q$ transport every full spinor to its root by the represented
link products and sum with coefficient $1/9$. The 81 disjoint-site
entries in each row block are real orthogonal transports times this
factor. Thus $QQ^T=1$, $Q C^{-1}Q^T=C_c^{-1}$, $Q\Gamma=\Gamma_c Q$.
Under a gauge change it intertwines fine and root transformations.
Within each cell no seam is crossed and each winding coarse hop retains
the AP sign. With $\lambda=\sqrt2 a^{3/2}\psi$ the mean
$T\lambda=Q\lambda/\sqrt3$ represents the physical arithmetic average
at spacing $3a$ since $3^{3/2}/81=1/(9\sqrt3)$.

Write $V_c=V/81$. Insert, on all $32V_c$ variables, the kernel
\[
 K_3(\chi,\lambda)=3^{-16V_c}
 \exp\{\tfrac32(\chi-T\lambda)^T C_c(\chi-T\lambda)\}.
\]
By translation and $\mathrm{Pf}(C_c)=1$ it integrates to one.
The ordered centered field covariance is $-C_c^{-1}/3$ by completing
the positive skew square. For each original spectator polynomial
$O(U,\lambda,\eta)$ with external tags, define
\[
 \rho_3[O](U',\chi)=\int_{\mathrm{fibre}}dU_{\rm free}
     \int d\lambda\,K_3\,G_\beta(U)e^{\lambda^TM_m\lambda/2}O .
\]
Integrating this over $\chi,U'$ gives the original undivided integral
coefficient by coefficient by finite Haar Fubini and Berezin expansion.
All integrated dimensions are even, so commuting integrations introduces
no exterior sign. This includes zero scalar coefficients, saturated
words and coarse images for which the corresponding independently
built coarse model would vanish. Normalization uses the original $Z_m$
only after the same identity for $O=1$.

## 2. Many retained scales

Apply the next integral to the **whole** preceding output. Put $b=3^j$,
$Q_b$ the product of the actual successive $Q$'s on the ordered gauge
images, $T_b=b^{-1/2}Q_b$. Each hierarchical path has weight $b^{-2}$,
and all coisometry and spin identities hold by composition. Successive
Haar changes give the ordered product of $b$ links. Holding that
product fixed, the intermediate solved triples can be inverted from
the root downwards. The free intermediate products and child variables
are just Haar coordinates on that fibre, by the same left translations.
For the fermions successive means compose and independent Gaussian
noises add. Their covariance coefficient obeys
$c_1=0$, $c_{3b}=1/3+c_b/3$, hence $c_b=(1-b^{-1})/2$.
The terminal kernel for $j>0$ is exactly
\[
 K_b=c_b^{16V_b}
     \exp\{(\chi_b-T_b\lambda)^TC_b(\chi_b-T_b\lambda)/(2c_b)\}.
\]
Indeed both sides integrate to one and have the same exponential
source polynomial by iterated completion of squares. Testing all
monomials determines every coefficient by complementary wedges.

For scale $i$ write $Q_i'$ for $Q_{3^i}$, $\chi_i'$ for its field,
$c_i'=c_{3^i}$, $C_i'$ for the charge matrix there. At fixed fine links
the joint centered noises have covariance
\[
 N_{ij}=-c_{\min(i,j)}'3^{-|i-j|/2}
      (C_i')^{-1} Q_i'(Q_j')^T .
\]
For $i\le j$ propagate the earlier noise by the later mean, using
$Q_i'(Q_i')^T=1$. For the opposite order take the negative transpose.
With left odd source columns $\xi_i$ (including linear combinations of
gauge-dependent rows), the integrated kernel exponential is
\[
 \exp\{\sum_i \xi_i^T T_{3^i}\lambda
            -\tfrac12\sum_{ij}\xi_i^TN_{ij}\xi_j\}.
\]
The minus comes from moving a source past one odd field. Multiplying
by the original coordinate source at $i=0$ includes arbitrary original
spectators by extraction. All contacts between distinct retained scales
remain present.

## 3. Transport of the exact axial law

At zero mass set $A\xi=\sum_i T_{3^i}^T\xi_i$ and
$J(\xi)=\exp(-\sum_{ij}\xi_i^TN_{ij}\xi_j/2)$.
After kernel integration the raw polynomial at fixed fine links is
$J(\xi)P_0(A\xi;U)$. Multiply it by the invertible factor
\[
 J(\xi)^{-1}\exp[-(A\xi)^TC^{-1}(A\xi)/2].
\]
The product is exactly $\widetilde P_0(A\xi;U)$. Since $A$ intertwines
the chiralities, rotating all coordinate sources by
$\exp(i\pi\Gamma_i^T/3)$ gives the common character $z^{q(b_{\rm flux})}$
from [flux §6](flux.md), with $b_{\rm flux}$ the six periods.
One can use unrestricted coordinate sources and afterwards restrict
to the desired rows. The multiplier stays **inside** each fibre when
its coefficients depend on links. Its inverse recovers each raw
coefficient including the multi-scale contacts. In particular the
original unrotated tags can be kept as independent variables and
differentiated in the simultaneous identity. No assertion that the
averaged density is Gaussian is used.

Equivalently for every mass define $\mathcal V$ to act on the original
$\lambda$ by $S\lambda=\Gamma(1-D)\lambda$, holding coarse fields fixed.
Differentiating the original change of variables *with* $K_b$ in the
integrand gives
\[
 \rho_b\!\left[\mathcal V O+
 (m\lambda^T C(1-D)\Gamma(1-D)\lambda-\nu)O\right]
 =-\sum_\alpha\partial_{\chi_\alpha}
       \rho_b[(T_b S\lambda)_\alpha O].
\]
Here $\rho_b$ uses the kernel in §2 and left derivatives. In fact
$\mathcal V K_b=-\sum_\alpha (T_b S\lambda)_\alpha\partial_{\chi_\alpha}K_b
=\sum_\alpha\partial_{\chi_\alpha}\!\big((T_b S\lambda)_\alpha K_b\big)$,
since moving the left odd derivative past the odd factor cancels the minus
sign; moving that divergence term to the right-hand side gives the displayed
minus sign.
This identity is for spectators independent of the terminal $\chi$.
For additional coarse spectators multiply the density identity and
use Berezin integration by parts, or extract the joint tags in §2.
The index and the mass insertion remain inside the fibre. This also
specifies the defect when a nonzero residual mass is used.

## 4. Complete density bounds

At each link configuration give a row $f\lambda+\sum s_i\eta_i$ size
$h\|f\|_2+\sum r_i|s_i|$, $h,r_i>0$. In each degree infimize the sum
of absolute coefficients times the product of row sizes over all
wedge decompositions. Sum over all degrees, then take the gauge
supremum on the **entire** compact domain, using the weighted zero
extension of finite §6. Write the resulting norm as $\|\cdot\|_{h,r}$.
Hadamard applied to scaled coordinate coefficients proves definiteness.
Concatenation gives submultiplicativity with constant one. A normalized
Grassmann Gaussian with ordered covariance norm at most $M$ contracts
$2p$ rows by at most $M^p$ times the product of their Euclidean norms
by the row-span factorization of [temporal §1](temporal.md).
Expanding each row into its mean, noise and tags therefore gives
\[
 \|\mathbb E F(B\chi+\zeta,\eta)\|_{h',r}
 \le\|F\|_{\|B\|h'+\sqrt M,r}.
\]
The product of the three-term row bounds sums every choice of noise
subset. No separate Wick multiplicity is needed.

Factor out $d\gamma=2^{-16V}d\lambda\,e^{\lambda^TC\lambda}$, of
covariance $-C^{-1}/2$. Under $K_b$ the output covariance is
$-(c_b+1/(2b))C_b^{-1}=-C_b^{-1}/2$.
The cross block is $-C^{-1}T_b^T/2$, so subtracting
$T_b^T\chi_b$ from the fine field gives zero cross covariance and
residual covariance $-(1-T_b^TT_b)C^{-1}/2$.
The joint Gaussian exponent for sources thus factors in the new
variables, proving conditional integration against the stated
reference even if the *physical* covariance does not exist.
For $b\ge3$, $2/\sqrt b+1/\sqrt2<2$. Thus at $h=h'=2$ the exact map
on relative densities is contractive, also after conditional probability
Haar integration by the triangle inequality.

The microscopic density relative to this reference is
\[
 2^{16V}G_\beta
 \exp(\lambda^TC(D_m-2)\lambda/2+\sum_i\eta_i f_i\lambda).
\]
The quadratic exponent has norm at most $h^2\|C(D_m-2)\|_1/2$,
where the subscript 1 means trace norm. Expand by singular vectors
and retain the displayed half. Since $\|D_m-2\|\le
K_m=(|m-3|+|1-m|)/2$, $W_\beta\le e^{\beta-2}$, the norm of the
whole density at radius two is at most
\[
 \exp\{(16\log 2+6\beta-12+64K_m)V+2\sum r_i\sup_U\|f_i\|_2\}.
\]
Local insertions cost their product norms. Each retained mean row
has factor $b^{-1/2}$, a degree $s$ mean costs $b^{-s/2}$, and
physical test rows have the powers in temporal §1 with $a$ replaced
by $ba$ when sampled there. Tags retain their weights. An extensive
bound $e^{kV}$ becomes $e^{b^4k V_b}$. This last loss is explicit.
The estimates prove norm membership and bounded exact operations.
They do not supply small local interactions, a fine fluctuation gap
or cutoff-uniform ratios for the critical measure.
