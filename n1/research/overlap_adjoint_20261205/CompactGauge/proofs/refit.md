# The mass direction on the complete fitted integral

## Local logarithm and the actual insertion

On one simple copy use [the fitted real family](fit.md).
Let $B_s$ be the product of its actual auxiliary columns from
$N$ to $s$ in substitution order including the factors $e^{z/2}$.
Write $Z_{1,m}$ for the original left-source polynomial at fixed
fine links. Set $\eta'=(1-m)^{-1/2}B_s^T\eta$ with the branch
equal to one at zero. For an additional measured source $\zeta$
the contact conversion in [the full words](frame.md) gives

$$
\begin{aligned}
 e^{-(\eta')^TC^{-1}\eta'/2} Z_{1,m}(\zeta+\eta')
 &=e^{\zeta^TC^{-1}\zeta/2+\zeta^TC^{-1}\eta'}
   \Phi(e^{mD_X}\Psi_\Pi;\sqrt{1-m}\,\zeta+B_s^T\eta),\\
 D_X&=-X_{\rm op}^TC X_{\rm op}/2\\
 &=\sum_{\substack{o,i\\\mathrm{sites,\ adjoint\ colors}}}
    (X_{+,1}X_{+,2}-X_{-,1}X_{-,2})(o,i).
\end{aligned}
$$

Here the two $X$ pairs are the chiral components of $X_{\rm op}$.
For example moving the contact through the two derivatives of
the mass insertion in the physical polynomial produces the
dilation on each unpaired slot. In a principal-angle block
of [the paired states](frame.md), write $c,s$ for the cosine
and sine. The signed operator $D_X$ maps the filled minus
pair to the sum of empty and fully occupied states, and
maps each of these two states to the filled plus pair.
It kills the filled plus pair and the mixed terms. Indeed
$X_1 X_2=a_1^\dagger a_2^\dagger$, $-X_3 X_4=-a_3a_4$
in the local order. Consequently the transformed wedge has
coefficients
$$
 (c^2+m^2s^2)|12\rangle+cs(|14\rangle-|23\rangle)
   +s^2|34\rangle+m s^2(|\emptyset\rangle+|1234\rangle).
$$
The same computation on an unmatched empty or full state
adds $m|12\rangle$. In the four-slot Berezin algebra the
empty coefficient of a principal block is
$-(c^2+m^2s^2)$, the top coefficient is one. For the two
intermediate principal pairs the upper entries of $CD_m$
are $-(c^2+ms^2)$ and $c^2+ms^2$ and the off-diagonal
block is $-(1-m)cs\,i\sigma_2$. Taking the negative signed
complement for each pair gives precisely the expansion
above with the contact and the factor $\sqrt{1-m}$ on
each remaining source and the fragment sign $-1$.
The product sign is one. This proves the two-line and
unmatched-line calculation of
[the local action (1)–(3)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ff2cee93356a0647a1d9b3fce122dde99ac5a916/n1/research/overlap_adjoint_20261205/overlap_charged_action_dec25.md)
on the whole paired frame since the scalar commutes
with its changes. Undo the auxiliary dilation before restoring a
contact. In particular the mixed term with $\zeta$ is present.

Integrate over all finer arguments with their likelihoods and
apply $\Phi^{-1}$ at the held output to obtain $\mathcal H_s$ at
$\zeta=0$. The map $\mathcal E_H$ taking ordered excitations on
$\ker H\oplus\overline{\operatorname{ran}H}$ into the ket at
projection $H$ is unitary. In an adapted basis it just fills a
subset of the empty levels and removes a subset of the occupied
ones. The local logarithm on the weak chart is

$$
 W=\log\left(
  \mathcal E_H^{-1}\mathcal H_s/
                     \langle\Psi_H,\mathcal H_s\rangle\right).
$$

At zero mass the divisor is the exponential in [the kinetic
reading](fit.md). Excitation monomials anticommute by slots,
so the two even exponents add. This gives exactly the graph
excitation and the projected positive-degree regular logarithm.
The graph vanishes at identity. The scalar-line pairing uses
**all** degrees of the original polynomial, including saturation.
In degree two this logarithm equals the two-excitation numerator
divided by the entire line. At zero mass its same-type coordinates
vanish by the charge of each local term. The opposite constant
vanishes by the vector test in [the fit](fit.md).

For a direct check of the direction, let the operation of one
held letter on excitations be exterior multiplication $\ell_i$
plus contraction $\iota_i$. Conjugating by $e^W$ adds multiplication
by $\iota_i W$. Thus the change of the normalized degree-two
logarithm by an ordered held pair is

$$
 (\ell_1+\iota_1 W_2)(\ell_2+\iota_2 W_2)+\iota_1\iota_2 W_4 .
$$

The scalar derivative cancels against the line derivative.
In particular dropping the fourth degree would give a different
prescription. For example if
$W_4=7 e_1\wedge e_2\wedge e_3\wedge e_4$ in four exterior
slots with $\iota_i$ the corresponding left derivatives,
$\iota_1\iota_2 W_4=-7e_3\wedge e_4$. The
[mixed-source tests](../checks/charged.py) keep an extra
unobserved unit block to retain the even orientation and
compute this term by differentiating the normalized coefficient.
On the paired waves below the leading term has
error at most $C_j q_f$ from one. The others cost
$C'_j(\|E_s\|+\|E_s\|^2)$ by the two projector sums, using
the second contraction in supremum and the translation sum
on the first. They are small by delay. The reference kinetic
symbol has derivative $i\gamma_\mu/2$ and the reference mass
derivative is one. Therefore the physical local coefficient is
twice the same-type reading divided by $a_s$.

## Transport of the signed pair with varying slot weights

Use the two ordered coordinates of $D_X$ with the minus sign
on the holes. A short constant test $P_3$ of the coefficient
includes $h_s^2$ at level $s$, with the same short cutoff as in
[the integrated step](step.md). For color use any one matching
color in a real orthonormal frame. The two Weyl exterior squares
are lines, and the only invariant color bilinear is the metric.
A spin reflection interchanges the chiralities. Its Weyl matrices
have determinant one because they preserve $i\sigma_2$ in the
paired frames. The phases on the ordered pairs are $(-i)^2=i^2=-1$,
so the signed coordinates are exchanged. Pair conjugation
conjugates each coefficient. This proves the real scalar
direction $v=(1,1)^T$ of
[the signed line §1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf46735512cdf9006add96e01a032e548d3d587d/n1/research/overlap_adjoint_20261205/overlap_charged_scalar_dec25.md).
The two characters $2,-2$ coincide modulo four. In this case a
symmetric off-diagonal entry is allowed. For $m_{\rm ad}>4$ it
vanishes by the distinct characters. The argument uses both
characters, with no continuous chiral symmetry assumed.

Here is the restricted linear construction on these two columns.
Keep a single assigned root at each occurrence including every
forced contribution, with signed images on the corresponding
assignments. Let $T_s$ refer to the resulting linear operation
from one child, including the short scalar extraction. For
an even mark with the short constants already taken out, the
one-child estimate is $C_j R^{-3}$, improved to $C_j R^{-4}$
if its weight-three readings vanish. The signed leading reading
on a constant test is
$R^{-3}(h_s/h_{s+1})^2 P_3$ with error $C_jR^{-4}$ times
the input norm.

To see the estimates, distinguish that occurrence before using
the two tree sums in [the step](step.md). A scalar has no
linear adjoint invariant and its first possible nonconstant
term contains two curvatures, costing $R^{-4}$. A contracted
pair uses $b_R/h^2\le R^{-j-3}$, four open slots cost $C_jR^{-6}$,
and two open slots cost $C_j R^{-3}$ at a fixed child. Subtract
their actual lifted constant. One spatial difference then gains
$R^{-1}$ by [the two end estimates](history.md), and a gauge
difference incurs a curl after the root-fixed gradient is removed.
The principal alias at zero supplies exactly the constant, with
a ratio of the two slot weights for **each** slot. The Taylor
remainder, one extra unmarked vertex and the full seed and long
contributions are below $R^{-4}$ with the stated choices. These
are the weight-three and weight-four cases of
[the rooted linear proof (2)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bf46735512cdf9006add96e01a032e548d3d587d/n1/research/overlap_adjoint_20261205/overlap_schedule_columns_dec26.md).
With the scalar outside, the lowest positive even weight is three.
In particular the same upper bound including the newly extracted
scalar applies to higher even mass coefficients. At birth keep
the unmasked raw $D_X$, including its bad part on flags.

Start with the two local signed pairs divided by $h_N^2$.
If $U_{s+1}$ is the unit-reading column, average its images over
the $R^4$ children once, calling the result $B$. Put
$M_s=P_3 B$, $U_s=B M_s^{-1}$. For a uniform profile the
averaging is on the full parent fiber. With
$\theta_s=(h_s/h_{s+1})^2$ this gives

$$
 P_3 U_s=1,\qquad
 \|\theta_s^{-1} R^3 M_s-1\|\le1/4 .
$$

Indeed split the incoming array into a compact unit-reading
representative and its zero-reading remainder. The former has
fixed norm at the given order. The latter gains the additional
$R^{-1}$ even after multiplication by $R^3$. Since
$\theta_s\ge1/4$, choose the output bound above eight times the
leading compact bound divided by the minimum weight ratio.
Then choose the incoming ratio large enough to absorb the
known neighboring bound times $C_j/R$. This proves induction
for all truncations of a plateau and its transition. At low
fixed test orders one can use the corresponding fixed norms.
For growing orders the column bounds are among the delayed
constants, so their product with $h_s^2$ is bounded by
$C M_{0,s}^{1/100}$. This uses a single column bound per level
in this last inequality, not their product over all levels.

Let $c_{t,s}$ denote the eigenvalue on $v$ of the ordered
inverse product from $s$ to $t$. Equal diagonal entries and
equal off-diagonal entries follow from the two symmetries,
continued holomorphically. Both eigenvalues are positive on
the real fit. The actual derivative per parent is

$$
 h_N^2 M_{s,N}^4 c_{N,s}^{-1} U_s v .
$$

The factor $R^4$ multiplying the average at each stage is the
number of child roots. No scalar of charge zero is produced
at first order. In the next formulas $b_N^{\,c}$ denotes the
bare mass tangent, distinct from a cover radius. Restoring the
constant reading on the terminal pair gives

$$
\begin{aligned}
 b_N^{\,c}
 &= a_0 M_{0,N}^{-4}(h_0/h_N)^2 c_{N,0},\\
 (4/5)^N&\le b_N^{\,c}/a_N\le (4/3)^N
                           &&\text{on the real family},\\
 |b_N^{\,c}|&\le a_0 M_{0,N}^{-99/100}
                           &&\text{on the complex trial disk}.
\end{aligned}
$$

In fact the eigenvalues of the normalized $M_s$ are within
$1/4$ of one, and $\prod_s\theta_s=(h_0/h_N)^2$ cancels the
weight factors exactly. Require $R^{1/100}\ge4/3$. The same
upper estimate applies on each subinterval. Omitting this
weight ratio would alter the physical tangent at every ramp.

## Analytic disk before physical division

Perturb the microscopic exponent by $m=b_N^{\,c} u$ on this
orbit, on a smaller complex disk of terminal shifts. First keep
the fitted auxiliary columns unchanged. At level $s$ sum absolute
coefficients of positive powers $k$ of $u$ at the assigned root
with factor $(r M_{0,s}^{7/10})^k$ for a small constant $r$.
The linear term $J_s^m$ in this norm obeys

$$
 \|J_s^m\|_s\le C_m r M_{0,s}^{-28/100}.
$$

Indeed the exact coefficient is
$a_0 h_0^2 M_{0,s}^{-4}c_{s,0} U_s v$. Use the preceding
two $1/100$ losses for the inverse eigenvalue and the column
with its slot weights. Let $Y_s$ denote the terms of degree
at least two and $V_s^m$ the new scalar at this step. Earlier
scalars remain outside. Initially $Y_N=0$.

For one ordinary variable the nonlinear bound at equal radii is
$p_s T^2$ for input norm $T$ with $p_s T\le1/2$. Here are the
multiplicities in applying [the restricted ball argument, §7](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/ff2cee93356a0647a1d9b3fce122dde99ac5a916/n1/research/actual_C16_analytic_revalidation_20261231/C16-corrected-unmarked-analytic-clauses.md).
A site hit on a support of cover $n$ costs at most
$C(1+b)^4(1+n)^4$ possible roots. Use a spare cover exponent.
For a prescribed output root distinguish one incoming vertex
above it, paying at most $R^4$ choices. Its placement reduces
the original factorial by one factor. On the other vertices
the degree sum uses ordinary convolution of the coefficient
series. No extra label permutations enter. Old packing entries
are selected once subject to disjointness. Keep an occurrence's
origin even if its slots contract. All pairings are made on the
reduced lists with the one comparison charge for the full region.
For the bare mass the generators are products of anticommuting
$X$ slots and a repeated slot vanishes before absolute estimation.
Increase the mass-vertex majorants by the reciprocal of $T$
times a sufficiently small reciprocal polynomial, so both
connected sums and the restoration of missed masks have ratio
at most $1/2$. The rooted sum is now bounded by a polynomial.
Outside the linear operator there are at least two such vertices.
Undo two factors and increase the polynomial to obtain the
claimed bound, including the newly extracted scalar.
The case $T=0$ is exact. The same derivative count applies
because each derivative is assigned once on a fixed support.
Keep the actual contour sums and signs on the linear operator.

Take $\gamma=1/25$ and $p_s\le P M_{0,s}^{1/100}$ by delay
and enlargement of a fixed $P$. Assuming the total input norm
at $s+1$ is at most $K'r M_{0,s+1}^{-\gamma}$, decrease the
radius on the linear image of $Y_{s+1}$, giving $R^{-14/10}$.
The child sum costs $C_j R^{4-3}$. Thus

$$
 \|Y_s\|_s+|V_s^m|_s
 \le C_j R^{-4/10}\|Y_{s+1}\|_{s+1}
           +P(K')^2 r^2 M_{0,s}^{-7/100}.
$$

Require $C_j R^{-4/10-\gamma}\le1/2$ when fixing the ratio.
Choose $K'>C_m$, $K_2\ge2P(K')^2$, then $r>0$ so
$rK_2\le K'-C_m$, $PK'r\le1/2$ and $r\sup|b_N^{\,c}|\le1/2$.
Induction bounds the left side by $K_2 r^2 M_{0,s}^{-\gamma}$.
Each Taylor coefficient is the original polynomial insertion
by the exact substitution on these same supports. For this
fixed finite history the extensive scalar can be exponentiated
and removed from the intrinsic logarithm and the gauge Hessian.
The radius just proved is uniform in period and depth for these
local readings. It need not be a uniform zero-free disk for the
physical partition.

## Mesh test and genuine kinetic refit

At identity test $W_2$ with a matching color and the ordered
dual Weyl pair at $p,-p$ where $p=q_f\epsilon$ and
$\epsilon\in\{-1,1\}^4$. Average all sixteen signs. Use the
negative sign on the conjugate-projected hole pair. The unit
plane waves contribute $n_s^{-4}$ cancelled by the translates.
Reflection and pair conjugation give equal real readings $\mu_s$
on real perturbations, and equality continues analytically.
The short constant reading gives the exact tangent above.
Two phase differences cost at most $8|p|d_o(I)$, and the
projectors cost $C_j|p|$ by the strip. On longer terms use
the spare cover weight on the actual spin mesh. It follows that

$$
 \mu_s(0)=0,\quad
 \left|
 \frac{h_s^2 c_{N,s}}{h_N^2 M_{s,N}^4}\partial_m\mu_s(0)-1
 \right|\le C_j\left(q_f+e^{-A\lceil L(J_s)^{1/3}\rceil}\right)
 \le1/4 .
$$

At the bare end use the projected raw slots. This also gives
$|b_N^{\,c}\partial_m\mu_0(0)/a_0-1|\le1/4$.

Vary the terminal target by $\lambda$ in an interior disk and
add $z$ to the last fitted wave, keeping $b_N^{\,c}(\lambda)$
fixed in the $z$ variation. Let $F_g$ be the intensive gauge
reading minus the prescribed target $x_*$ and $F_f$ the complete
opposite-type wave reading. The last step has a fixed positive
wave disk by its two Gram gaps. The previous bounds with that
one disk decreased apply before its final short adjustments.
After division by the held line, the gauge test is bounded
using the two direction estimates and the average over roots.
Thus $F=(F_g,F_f)$ and $f=\mu_0/a_0$ are bounded holomorphic
functions on a smaller fixed polydisk in $(\lambda,z,u)$.
In particular this uses the entire perturbed local logarithm.

At $z=u=0$ the residual is $(\lambda,0)$. A single mass derivative
has charge $2$ or $-2$, so neither kinetic reading receives it.
By [the wave derivative](fit.md) the Jacobian at the origin is

$$
 DF=\begin{pmatrix}
  1&\partial_z F_g&0\\
  0&\partial_z F_f&0
 \end{pmatrix},\qquad |1+\partial_z F_f|\le3/16 .
$$

Let $A$ be the first two columns, and take $K\ge1$ bounding
$\|A^{-1}\|$ and the second derivatives as bilinear maps on
a smaller disk. For $2K^2\rho\le1/2$, the map
$w\mapsto w-A^{-1}F(w,u)$, $w=(\lambda,z)$, has derivative
norm at most $1/2$ for $\|w\|,|u|\le\rho$ and takes zero
within $K^2|u|^2$ of zero. This proves a real-on-real analytic
refit $\|w(u)\|\le2K^2|u|^2$ with both kinetic readings fixed.
In particular the microscopic inverse coefficient changes by
at most $(400/399)2K^2|u|^2$.

On this refit $f(0)=0$ and $|f'(0)-1|\le1/4$ since $w'(0)=0$.
If $|f|\le M_f$ on a smaller fixed disk of radius $r_*$, then
$|f(u)/u-f'(0)|\le2M_f|u|/r_*^2$ for $|u|\le r_*/2$.
Thus on a fixed smaller disk the real reading satisfies
$1/2\le f(u)/u\le3/2$ for real $u\ne0$, with the same absolute
bounds on the complex quotient. This also holds at fixed inputs
$w=0$. No oddness of $f$ was used. For $m_{\rm ad}=6$, three
equal charged vertices are neutral and two can contribute to
the opposite mass coordinate.

## The physical response on this family

Apply [the separated Ward determination](separated.md) and
[the two original trace rows](mass.md) to every invariant
block in the **sum**, with all real positive masses first and
then with zeros by continuity. They are measured independently
of the auxiliary reference-line pairing. In the local variable
$u$ the physical reading $H=2\widehat m/a_N$ and the local
reading $2f$ obey

$$
 H(u)=2\,b_N^{\,c}(\lambda(u))u/a_N,\qquad
 H'(0)=2b_N^{\,c}(0)/a_N\ge2(4/5)^N .
$$

The ratio identity is an identity of undivided analytic functions
at each field. The full derivative of the Wilson weight, the
Pfaffian and all other couplings cancels in that ratio even on
a refit. Cauchy for $b_N^{\,c}$ on the fixed terminal disk and
the bound on $w(u)$ give
$|b_N^{\,c}(\lambda(u))-b_N^{\,c}(0)|
 \le C a_N(4/3)^N |u|^2$. Decrease the disk to make this at most
$b_N^{\,c}(0)/2$. On the real interval this proves

$$
 \frac13\,\frac{b_N^{\,c}(0)}{a_N}
 \le\frac{H(u)}{2 f(u)}
 \le 3\,\frac{b_N^{\,c}(0)}{a_N} .
$$

The real physical trace denominator is at least $1/144$ on the positive
side including zero, without any restriction on the other real
couplings. For common **signed** perturbations use the smaller
finite neighborhood of [the same rows](mass.md). For example
let $\delta_{\rm phys}$ be the smaller of its radius and
the radius in separated at the fitted point,
and choose $u$ so $2(400/399)K^2 |u|^2\le\delta_{\rm phys}/2$ and
$a_N(4/3)^N |u|\le\delta_{\rm phys}/2$ as well. Both the physical
vacuum and the undivided measured denominator then have preserved
sign, with the latter at least $Z_0(1/144-1/1000)$ in initial
unnormalized units. In particular a strict two-sided check can
be made on an actual refitted interval even if some negative-mass
Pfaffians change sign. For a common bare $m$ invert each analytic
$m(u)$ on this interval after reducing once more so
$|m'(u)-b_N^{\,c}(0)|\le b_N^{\,c}(0)/2$. This is possible by
Cauchy, or the inverse function theorem at the finite regulator.
Take the minimum image radius over the finite set of orbits.
The zero is unique there and common to them. At endpoints
$\pm m_*$ the absolute undivided numerator is at least
$m_* Z_0(1/144-1/1000)$ in the same units.
This finite sign check is separate from the choice of positive
residual for the sharp spectral estimates.

## Central and zero-dimensional blocks

Fix the toral kinetic form of [the action](finite.md) and use
$g_0=\exp[-\log^2(1/a_N)]$ on this block for the continuum
construction, in the unit $n_0a_0=1$. This implements the
canonical free Maxwell normalization. In fact the quadratic
Wilson coefficient on $X=g_0 x$ in the corrected face logarithm
is $\|x\|_{\rm kin}^2/2$. The residual is bounded by
$C g_0^2(\|x\|^2+\|x\|^4)$ on a fixed smaller chart by the
even Taylor expansion. There is no self-coupling of the toral
spin field and the adjoint Wilson shifts depend only on the
flat component connection. On a parallel box the fermion
symbol is the free one of [the regulator](finite.md). Its
kinetic derivative is $i\gamma_\mu/2$ and the only mass
coordinate of the scalar perturbation is the bare one.
In particular the same measurement gives $2m/a_N$ with the
same calibration. There is no interacting running parameter
on the center. The earlier logarithmic-coupling estimates in
[the intermediate window](neutral.md) retain their stated
domain. The faster choice here makes every fixed inverse-power
loss on central polynomial products harmless. The global
sheets, the component projection and the toral zero-spin modes
are still required in passing to the physical limit.
A finite group has no mass or kinetic test. The exact law is
the flat sum at every subdivision.
