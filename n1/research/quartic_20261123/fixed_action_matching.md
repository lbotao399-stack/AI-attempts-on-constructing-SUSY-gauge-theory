# A native four-gluino matching term for the present regulator

## Claim and scope

For the gauge action in `n1/gauge_block.md`, with scalar contact
$\alpha_s=1/6$ and coefficient one on the positive plaquette term, the
degree-two homogeneous coefficient of the four-gluino tree functional
differs from that of continuum Yang–Mills. A gauge-covariant, exponentially
local lattice quartic cancels this coefficient for every set of small
on-shell external gluinos. This statement concerns four-gluino matching at
one homogeneous momentum order. It is not the complete quartic
supersymmetry Ward equation, and preservation of the regulator's exact
Ginsparg–Wilson chiral symmetry has not been established for this term.

Use the notation already defined in `gauge_block.md`: $z=k\cdot k$,
$T(k)=z\mathbf1-kk^T$, physical connection coordinate $a=J(k)A$,
scalar inverse covariance $L_s$, and scalar filter $w$. Denote the
Hessian expressed in this physical coordinate by

$$
H_a(k)=J(-k)^{-T}H_g(k)J(k)^{-1}
      =(\mathbf1+zE(k))T(k).
$$

The inverse pairings below are defined on conserved currents. No gauge
representative affects such a pairing.

## 1. The universal degree-six Hessian coefficient

The zero-image summand becomes exactly $w(k)^2T(k)$ after the change to
the physical coordinate. Thus **all** derivatives of the unknown matrix
$J(k)$ cancel from that summand.

Write the regular scalar covariance as in the repository,

$$
L_s(k)=\frac{z}{\Pi(k)^2+zR_s(k)},\qquad
b(k)=\frac{\Pi(k)^2}{\Pi(k)^2+zR_s(k)},\qquad
w(k)=3b(k)^2-2b(k)^3.
$$

At zero momentum $\Pi(0)=1$ and $R_s(0)=1/6$. The latter follows
because every nonzero reciprocal image has a vanishing cell factor there;
normal convergence permits evaluation of the sum. The exact polynomial
identity $1-w=(1-b)^2(1+2b)$ gives

$$
\left.\frac1{4!}\frac{\mathrm d^4}{\mathrm d\tau^4}
          w(\tau k)^2\right|_{\tau=0}=-\frac{z^2}{6}.
$$

Every derivative of $w(\tau k)^2-1$ of order below four vanishes.
No higher derivative of $\Pi$ or $R_s$ enters this coefficient:
$1-b$ first occurs at degree two with coefficient $z/6$.

The positive plaquette term becomes

$$
L_s(k)^2J(-k)^{-T}H_W(k)J(k)^{-1}.
$$

Its first scalar coefficient is

$$
\left.\frac1{4!}\frac{\mathrm d^4}{\mathrm d\tau^4}
L_s(\tau k)^2\right|_{\tau=0}=z^2.
$$

Since $q_\mu(\tau k)$ has degree-one coefficient
$\mathrm i k_\mu$, the degree-two coefficient of $H_W(\tau k)$ is
$T(k)$. Also $J(0)=\mathbf1$. Every nonconstant coefficient of
either inverse reconstruction matrix raises the total degree above six.
Hence this term contributes exactly $+z^2T(k)$ at degree six.

For every nonzero reciprocal image the repository proves
$w(k+2\pi l)\in z^2\mathcal O$, where $\mathcal O$ is the ring of
holomorphic germs at zero. Its square therefore has no homogeneous term
below degree eight. The reconstruction symbols and their physical-coordinate
inverses are holomorphic near zero. Normal convergence of the smooth-image
sum preserves this absence. These summands cannot contribute at degree six.

Combining the three statements proves

$$
\boxed{
\left.\frac1{6!}\frac{\mathrm d^6}{\mathrm d\tau^6}H_a(\tau k)
\right|_{\tau=0}
=\left(1-\frac16\right)z^2T(k)=\frac56z^2T(k).
}
$$

There are no corrections of degrees three through five to
$\tau^2T(k)$. Equivalently, the degree-two coefficient of
$E(\tau k)$ is $5T(k)/6$. This coefficient requires no nonlinear
reconstruction data and no choice of the cubic supersymmetry correction.

## 2. Exact current pairing and its leading difference

Normalize the coarse external gluino column at momentum $\tau p_i$ as
$\chi_i=\Pi(\tau p_i)u_i$, with
$\gamma\cdot p_i\,u_i=0$. The exact polarized Schur derivative in
`blocked_gluino.md` then gives the ordinary continuum current for the
internal physical gauge coordinate, for arbitrary internal pair momentum.
The current is conserved by the two external Dirac equations.

For any conserved current, the difference of gauge inverse pairings is

$$
H_a^{-1}-T^{-1}=-(\mathbf1+zE)^{-1}E.
$$

This is analytic near zero. Its degree-two coefficient at common momentum
scale is $-5T(k)/6$. Eliminating a gauge field from
$\langle a,H_a a\rangle/2+\langle j,a\rangle$ contributes
$-\langle j,H_a^{-1}j\rangle/2$. Therefore the corresponding
lattice-minus-continuum four-gluino term has degree-two coefficient

$$
\boxed{\frac5{12}\langle j,Tj\rangle
       =\frac5{12}\langle j,zj\rangle.}
$$

The second equality uses current conservation. The factor $1/2$ here
is essential; it disappears only after the complete four-leg polarization.

## 3. A native gauge-covariant subtraction

Define the adjoint site current by its pairing with an arbitrary adjoint
test vector $b_\mu(x)$:

$$
\sum_\mu\langle j_{\chi,\mu}(x),b_\mu(x)\rangle
=\frac12\chi(x)^TC\gamma_\mu[b_\mu(x),\chi(x)].
$$

The invariant color pairing implies
$j_{\chi,\mu}(x)\mapsto\operatorname{Ad}_{g(x)}j_{\chi,\mu}(x)$.
Use the same covariant scalar convolution $L_{s,U}$ already defined by
parallel transport along averaged coordinate-order shortest paths in
`gauge_block.md`. Then

$$
\boxed{
\Delta S_4[U,\chi]
=-\frac5{12}\sum_\mu
\langle j_{\chi,\mu},L_{s,U}j_{\chi,\mu}\rangle
}
$$

is exactly gauge invariant. It is exponentially local at each fixed Taylor
order by the existing locality bound for $L_{s,U}$. Its first field
degree is four, so it changes neither the quadratic action nor the cubic
Ward equation.

At (U=1), the degree-two momentum coefficient of $L_s(\tau k)$ is
$z$. The external factors $\Pi(\tau p_i)$ have value one at zero;
all their nonconstant coefficients contribute above the order under
consideration. Thus this subtraction cancels the boxed discrepancy for
**every** conserved four-gluino current at degree two. The subtraction is
not claimed to cancel the full momentum-dependent discrepancy or the other
quartic Ward sectors.

## 4. Exact four-leg value and independent Grassmann signs

Take the four external momenta, spinors, and colors

$$
\begin{aligned}
p_1&=(1,\mathrm i,0,0),&u_1&=(1,0,0,0)^T,&t_1&=T_1,\\
p_2&=(1,-\mathrm i,0,0),&u_2&=(0,0,0,1)^T,&t_2&=T_2,\\
p_3&=(-1,0,\mathrm i,0),&u_3&=(-\mathrm i,1,0,0)^T,&t_3&=T_1,\\
p_4&=(-1,0,-\mathrm i,0),&u_4&=(0,0,\mathrm i,1)^T,&t_4&=T_2.
\end{aligned}
$$

Their total momentum is zero; the first three momenta are independent;
all four are null; and all four Dirac equations hold. For
$j_{ij,\mu}=[t_i,t_j]u_i^TC\gamma_\mu u_j$, the complete channel data
are

| Pairing | Pair momentum squared | Current contraction | Grassmann sign |
|---|---:|---:|---:|
| 12,34 | 4 | $-2\mathrm i$ | +1 |
| 13,24 | -2 | 0 | -1 |
| 14,23 | -2 | $-2\mathrm i$ | +1 |

For the coefficient of the ordered product of the four external odd
generators, the existing discrepancy is

$$
\frac56\left[4(-2\mathrm i)-(-2)(0)+(-2)(-2\mathrm i)\right]
=-\frac{10}{3}\mathrm i.
$$

The script `fixed_action_four_gluino.py` separately constructs the current from
the Majorana bilinear with its original factor $1/2$, multiplies the
Grassmann polynomials in the fixed order, applies the pair momentum
squared, and inserts the native coefficient $-5/12$. Its result is

$$
\Delta S_4:\quad +\frac{10}{3}\mathrm i,
\qquad
-\frac{10}{3}\mathrm i+\frac{10}{3}\mathrm i=0.
$$

This is a checked fourth-order calculation for the present regulator.
Establishing a full supersymmetry Ward identity still requires the other
quartic sectors and their compatible transformation corrections.
