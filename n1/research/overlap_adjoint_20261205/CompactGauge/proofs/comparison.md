# Matching the cut integral on the fitted history

## Bare preparation and its scalar

Use the [comparison ket](cut.md) and keep the massless
physical input of [the iteration](continuation.md).
Work first on one untwisted simple factor. Use its
original bare collar and oriented projection $\Pi$,
not the auxiliary reference, for the following identity.
In a paired eigenbasis of $H_W$ of eigenvalues $\lambda$
the initial line is empty plus filled, with filled
coefficient $e^{2u\lambda}$ after evolution. Extract
that coefficient on the positive lines. Since
$\operatorname{Tr}H_W=0$, the result is

$$
 \bigwedge(e^{uH_W})\mathcal P
 =e^{u\operatorname{Tr}|H_W|/2}
 \exp\!\left[B^\dagger((1-\Pi)T_u)+B(\Pi T_u)\right]\Psi_\Pi,
 \qquad T_u=e^{-2u|H_W|}.
$$

Here the pair operations of [the comparison frame](frame.md)
create on a negative line and remove in reverse order
on a positive one. The two tensors have charges of
opposite sign. This computation includes every rank,
and the extensive scalar depends on the field.

At entry $N$ take $y=x_N$ and $u=b_N=\lceil\log^2 y\rceil$.
For $T=1-H_W^2/49$ take $97/98<q_0<q_1<q_2<1$.
By the [bare extension](frame.md) choose block length
$k$ with
$2\sqrt{4d}(4k+1)^4(97/98)^k<q_0^k$.
The absolute rows and columns of its extended powers
$T^n$, also through $J_N+1$ derivatives and their
fixed position moments, are bounded by $C'_j q_1^n$
with a positive local rate, $j=J_N$. Indeed only
these many factors lose the block bound and the
polynomial in $n$ is paid by the difference of rates.
On $|z|=q_2$ the two functions
$7\sqrt{1-z},\exp(-14u\sqrt{1-z})$ have moduli
bounded by $7\sqrt{1+q_2},e^{-14u\sqrt{1-q_2}}$
respectively. Cauchy coefficients and the geometric
sum give $C'_j$ and $C'_j e^{-c'_j u}$ on the
absolute extensions. Keep both Hermitian and paired
symmetries by averaging the corresponding images
with their full reads. The identities with projections
hold on the original support.

Send the identity part of each traced path to the
scalar, lifting seam signs in it. Its first variation
vanishes by the absence of a simple invariant linear
functional on each link at identity. On a good
short path of length at most $b_N$ use an axial
tree including all strips. The link deviations are
bounded by $C'_j(1+b_N)^C t_N$. Taylor at order zero
and one, and the two normalized direction factors
at higher orders, show that the regular cost of the
trace increment is at most

$$
 C'_j u\big[(1+b_N)^{C'_j}t_N^2+e^{-c'_j b_N}\big].
$$

For longer paths the spare length rate pays all
cover and hit costs. On a failed short mask join
to the assigned flags retaining every inspected
strip. Per flag at most $C'_j(1+b_N)^4$ roots
can occur. The logarithmic loss
$C'_j u(1+b_N)^4$ is below any required fixed
fraction of the flag exponent $c'_j S_y^2$ by delay.

On the original first exterior list insert the new
antisymmetric tensor $T_u J$ and its paired adjoint.
Both ends are projected on evaluation, since
$(1-\Pi)T_u J(1-\bar\Pi)=(1-\Pi)T_u J$ and
likewise on removal. The extensions on failed
branches are retained with cost
$C'_j(1+b_N)^{C'_j} e^{-c'_j u}$ including the
slot weights. All changes to $P_0(F)$ still use
the ordered comparison. The neutral average on
each rank change applies to its action on its own
incoming reference **before** the external charged
operators. None of the heat pairs is deleted by
that average. The additional $\mu D_X$ is a raw
third list on the left. Thus before this last
insertion the rough starting costs, including
the [physical collar remainder](step.md), satisfy

$$
 \|\widetilde E_N\|\le y^{-1}S_y^{K_0(j)},\quad
 \|(\widetilde E_N)_{\rm positive\ spin\ degree}\|
 \le C'_j(1+b_N)^{C'_j}e^{-c'_j b_N},\quad
 \|\widetilde K_N\|_{\rm hit}\le C'_j e^{-c'_j S_y^2}.
$$

A changed flagged comparison retains its full
operator cost and pays its distinct seed as in the
physical step. This estimate does not bound
$e^{u\operatorname{Tr}|H_W|/2}$ by a small constant.

## The additional pair and the reset

Allow all even charges on the comparison input.
For a translated regular array let $P_{\rm sc}$ be
its short equal-type constant pairing per site,
including $h_s^2$. Use the signed coordinates of
[the mass direction](refit.md). Both readings agree
by reflection and paired reality on real data, then
by complexification of the real constraints. Each
Weyl exterior square has one invariant line and
the simple adjoint has just the metric bilinear.
A cross pairing of opposite type has no constant
invariant spin scalar. Thus there is one additional
coordinate here even when $2=-2\bmod 2h^\vee$.
Use the signed alternating unit stencil $U_s$
divided by $h_s^2$ on its short good predicates.
It has $P_{\rm sc}U_s=1$, no wave or gauge reading
and bounded cost $C_j$. It can be represented
by the two constant exterior pairs in the actual
lists with the signs of $D_X$. At the bare input
use $D_X/h_N^2$ itself.

The short lifted bilinear symbol with its constant
removed has the form
$A(p)=Q(p)k(p)Q(-p)^T$ with
$Q=1-P_{s,N}$ for particles and
$Q(p)=\overline{P_{s,N}(-p)}$ for holes.
Differentiate $A(p)=Q(p)A(p)Q(-p)^T$. Since $A(0)=0$,
the first derivative is in the two bands at zero.
Full coordinate inversion acts there on the two
slots by the same sign from $\mathrm{chir}$, but
reverses the momentum derivative. Hence it vanishes.
For a displacement $z$ in the input replace translation
of the last flat end by
$T_z-1-\sum_{\substack{\mu\\\mathrm{axes}}}z_\mu\nabla_\mu$
by these two zeros. With $R=L_{s+1}$, at $|z|_1\le R$
the square-sum estimates on the two ends after moving
one difference to each cost $C_j |z|_1^2/R$.
Above $R$ use
$R(1+|z|_1/R)^{J_s-2}+R+|z|_1
 \le C_j(1+|z|_1)^{J_s-2}/R$
as in [the inherited step](step.md). The transported
row can be alternated with its transpose on the
same paths. There is no internal equal-type
contraction. All other charges at degree at least
four use the old absolute estimate. Thus the residual
with this further zero inherits the same bound
$C_j/R$ as the neutral residual.

For a coefficient $v_{s+1}$ of the additional
unit stencil the linear transmission is bounded by
$C_jR|v_{s+1}|$ and its reading has leading factor

$$
 \lambda_s=R(h_s/h_{s+1})^2 .
$$

This is the sum of $R^4$ child images with two
$R^{-3/2}$ ends. By [the signed column estimate](refit.md)
the error costs $C_j|v_{s+1}|$, including the
unprojected bare insertion.

Use the enlarged allowances of
[the varying comparison](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a77ff35846616ae7c7b52d796c7dac6aab4981ad/n1/research/overlap_adjoint_20261205/compact_bv_sqcd_20261228/simple_positive.md),
with the following choices and estimates on our actual
step. Put

$$
 W_s=w_s+2^{-(N-s)}x_N^{-1}S_{x_N}^{K(J_N)},\qquad
 r_s=x_s/Z(x_s)^{30}.
$$

Choose $K(j)$ after the first rough step above its
power $K_0(j)$ plus the finite additional powers
of $S_y$ in that step plus two. By delay
$S_y^{K(j)}\le y^{1/8}$,
$W_s\le2x_s^{-7/8}$ and
$1/2\le W_{s+1}/W_s\le2$. Use residual and packing
disks $2W_{s+1}$, gauge disk $2r_{s+1}$ about the
old center and
$|v_{s+1}|\le2W_{s+1}/(A_jR)$ with $A_j\ge1$ to
be chosen. In the trial norms only, $A_j$ denotes a
constant indexed by derivative order. It is independent
of the retained volume $A_t$ in the variation estimate. Put $\mu=v_N/h_N^2$ on entry.
With the wave solved as in [the physical reset](fit.md)
and $v'_s=P_{\rm sc}E'_s$ on the whole regular
output, we obtain

$$
\begin{aligned}
 \|E'_s\|+\|E'_s-v'_s U_s\|+h_{s+1}^2|z_s|+t_s^2|\Delta_s|
       &\le C_j(W_s/R+R|v_{s+1}|),\\
 |v'_s-\lambda_s v_{s+1}|&\le C_j(W_s/R+|v_{s+1}|),\\
 \|K'_s\|_{\rm hit}&\le C'_j e^{-c'_j S_{x_{s+1}}^2}.
\end{aligned}
$$

Here $C_j$ precedes the ratio choice. To verify this
on the enlarged disks, all additional inherited hits
after conversion cost at most $p_s x_{s+1}^{-1/2}$.
In the two tree sums increase the distinguished family
of cost $\eta$ and all other perturbations separately
to the inverse polynomial threshold. Undoing both
increases costs $p_s x_{s+1}^{-1/2}\eta$ on
nonprincipal terms. Repeated inherited occurrences
use $\eta^2\le x_{s+1}^{-1/2}\eta$ after delay.
On flags use the compulsory gain with the original
held predicates. The two unmarked cumulants are
unchanged. The lone residual uses the two zeros
above. At entry its rough transfer instead uses
$p_s y^{-1} S_y^{K_0(j)}\le W_{N-1}/R$.
This explains the need for the additional allowance.

For the wave use the common trial radius a fixed
pre-ratio multiple of
$(W_s/R+R|v_{s+1}|)/h_{s+1}^2$ with the maximum
over the input disk. It is below the old
$x_{s+1}^{-1/2}/2$. The same inverse slope works
since only opposite types contribute its principal
term. The mass reading from this change is at most
$p_s x_{s+1}^{-1/2}|z_s|\le W_s/R$. The two
kinetic adjustments cost $C_j(W_s/R+R|v_{s+1}|)$
in regular norm and this divided by $t_s^2$
in coupling units. The flagged cost in the exponent
is at most
$C'_j(1+b_{s+1})^{C'_j}(W_s/R+R|v_{s+1}|)/t_s$,
which tends to zero with the delays. Mask restoration
and the final extraction on identical predicates
are therefore within the bounds. This verifies the
complex-line estimates, with the actual fixed
real domains of integration.

## Simultaneous comparison fit

Set $v_0=0$. Give each trial coordinate its residual,
packing, mass and gauge norm with divisors $W_s,W_s$,
$W_s/(A_{J_s}L_s)$ for $s>0$, and $r_s$, respectively.
Use the maximum over the coordinates. Apply each local
map once to the trial input, returning

$$
\begin{aligned}
 E_s^{\rm new}&=E'_s-v'_s U_s,& K_s^{\rm new}&=K'_s,\\
 v_{s+1}^{\rm new}
    &=\lambda_s^{-1}(v_s-(v'_s-\lambda_s v_{s+1})),&
 \beta_i^{\rm new}&=c_i+\delta+
       \sum_{\substack{0\le s<i\\\mathrm{steps}}}\Delta_s .
\end{aligned}
$$

Here $c_i$ are the original reference centers and
$\delta$ is the same terminal displacement as in
the physical fit. On the doubled ball the residual
output costs at most $C_j(1/R+4/A_j)$ and the mass
output at most, for $i=J_s$,

$$
       16 A_j/(A_i L_s)+8 C_j(A_j+1)/R ,
$$

omitting the first term at $s=0$. We used
$\lambda_s^{-1}\le4/R$ and subtracted the leading
term before estimating the difference. Take $A_j$
large in the residual bound, then the ratios for
their own and their next-neighbor conditions so
these and the packing bound are below $1/64$.
This does not require choosing a preceding ratio
after an infinite list of its successors.

For clarity bound $|\Delta_s|$ by $d'_s$ obtained
from the first inequality of the reset on the
doubled ball. Its contribution from $w_s$ costs at
most $C_j/S_{x_s}$, taken below
$(r_{s+1}-r_s)/256$ by the delay, as in
[the original fit](fit.md). For the extra terms
$S_{x_N}^{K(J_N)}\le x_N^{1/8}$ and
$C_j\le x_s^{1/8}$, so they are at most

$$
 C 2^{-(N-s)} x_s^{1/4}
               (x_s/x_N)^{7/8}\le C 2^{-(N-s)}x_s^{1/4}.
$$

Therefore
$\sum_{\substack{s<i\\\mathrm{steps}}}d'_s
\le(r_i-r_0)/256+C 2^{-(N-i)}x_i^{1/4}\le r_i/64$.
The displacement itself costs at most $1/8$ and is
constant in this derivative. Cauchy on unit-direction
lines from the unit ball inside the doubled domain
gives a Lipschitz bound $1/64$ there. The output
lies inside that ball. Use common lists with coefficients
extended by zero where absent. These lists can be
formed in descending order from their allowed supports,
whereas coordinate values are solved simultaneously.
The product of the completed absolute-sum spaces
with their closed linear symmetry and short conditions
is complete. Convergence of derivatives on real
regular charts follows by integration on chart segments.
Iteration gives the unique fixed point there, real
for real displacement by the conjugations. Its bare
comparison coefficient $\widetilde\beta_N-2l\kappa$
is positive. The mass update enforces $v'_s=v_s$.

In the system with the physical initialization the
original solution has $v_s=0$ by the cyclic rule
$2h^\vee\ge4$. At common inputs the two updates
differ only at the top step, since none of the
neutral projection operations deletes an occurrence
after an external charge has been attached. Use
$e_s$ for the largest normalized coordinate difference
at level $s$. It is at most two. Below the top step
the residual and packing differences cost at most
$e_{s+1}/64$, the mass difference at $s+1$ at most
$\max(e_s,e_{s+1})/64$ and the gauge difference at
$i<N$ at most
$r_i^{-1}\sum_{\substack{s<i\\\mathrm{steps}}}d'_s e_{s+1}$.
In weighting by $2^{N-i}$ a neighbor costs at most
two, and the last sum has factors $2^{s+1-i}\le1$.
Hence for $D=\max_i 2^{N-i}e_i$,
$D\le\max(4,D/32)$, using the direct bounds on the
two highest levels. With the same Cauchy estimate
for the wave below the first step this gives

$$
 e_s\le4\cdot2^{-(N-s)},\qquad
 h_{s+1}^2|\widetilde z_s-z_s|
      \le C_j W_s\,2^{-(N-s)} .
$$

No comparison of the two extensive scalars follows
from this statement. They will be removed separately.

## Separate normalization on every cut sector

On the untwisted reference use $u_s$ and
$\widetilde u_s$ for the respective total extracted
constants at $s$. Sum these over all copies on the
base. At any allowed sector use $f_s,\widetilde f_s$
for the unnormalized output densities with just these
respective **reference** scalars removed. Write
$d_s^{\rm vac}=e^{-u_s}\mathcal Z_{\rm ref}$,
$\widetilde d_s^{\rm vac}=e^{-\widetilde u_s}
\widetilde{\mathcal Z}_{\rm ref}$. In particular the
two empty numbers refer to the untwisted law even
when the densities are twisted. Work at the same stop
$t$ as in [the variation bound](variation.md), or at
a fixed lower stop. There $A_t=o(N)$ since
$\log H_N\le C(1+N)^2$. In reference sectors,

$$
 \max(\|f_t\|_\infty,\|\widetilde f_t\|_\infty)
       \le e^{C A_t},\qquad
 \|\widetilde f_t-f_t\|_\infty\le
                        2^{-(N-t)} e^{C A_t}.
$$

The stationary data agree on the observed lattice.
Telescope the regular exponent and packing with a
single distinguished change costing $C V_t W_t e_t$.
The change of the clipped price costs at most
$C V_t r_t e_t$ times a delayed fixed-order constant.
Use the full [exponential majorant](vacuum.md).
That proof gives $d_t^{\rm vac}\ge e^{-C A_t}$.
Integrating the empty component of the difference
therefore gives
$|\widetilde d_t^{\rm vac}-d_t^{\rm vac}|\le d_t^{\rm vac}/2$
after onset. In particular the real reference heat
integral is positive, a conclusion which would not
follow from nonnegative reflected squares alone.

For all the [cut sectors](cut.md), including the
spatial restrictions, the corresponding estimates
hold with $2^{-(N-t)}$ weakened to $2^{-N/4}$.
We give the winding argument to specify where the
reference scalars are essential. On a chart covering
the full determining sets the heat kernels on the
original links, all signed charges, $S(F)$ and the
first inverse are identified by the relift on that
chart. Phase compatibility uses the [rank residue](index.md)
on each actual permutation orbit and the finite
diagram action, which need no extension of this
comparison sector to a $G$ bundle. On the changed
records use the connected length or winding path
in [the sector estimate](sectors.md), with the same
proof also on the extended residual ball. Indeed a
distinguished difference on a common sector is
estimated without using a zero on that difference.
All additional mass stencils cost $C_jW_s$ or
less, all other hits are within the enlarged
convergent tree domains, and the differentiated
comparison step is bounded by a fixed power of
$1+x_{s+1}$ by the completed sums. At bare entry
the changed trace away from a common patch has the
additional factor at most $C'_j b_N$ against its
positive length rate. Thus for both fits the changed
arrays at $s$ and the extra scalar per root there
cost at most $C e^{-c(n_s/b_s)^{2/3}}$ by the
winding series, after the fixed delays. Keep the
sector scalar change once per level, including the
very first trace contribution.

Take $s_*=\lceil4\log_3(N+2)\rceil$, so $t<s_*<N-1$
eventually. At and above it the winding bound is
at most $C\exp(-c'N^{38/15})$, also after summing
the scalar volumes at those levels with a smaller
rate. On the aligned short arrays the two fits at
$s_*$ already differ by $4\cdot2^{-(N-s_*)}$ in
trial norms. Below it propagate their actual
same-sector difference, including the changed
trial parameters, on the common masks. The product
of losses times $V_{s_*}$ is at most

$$
 V_{s_*}\prod_{\substack{0\le l<s_*\\\mathrm{levels}}}
                 (1+x_{l+1})^C
 \le V_0\exp[C'(1+s_*)^2\log(2+s_*)]=V_0\,2^{o(N)} .
$$

Here $n_s/b_s\ge c H_s^{19/20}$ and
$\log H_s\le C(1+s)^2$. Thus the incoming differences
and the **differences of the two sector scalar
changes** below $s_*$ cost at most $2^{-N/3}$
at fixed period, after summing those levels.
Each individual scalar change has total absolute
cost bounded by the winding sum. Restore their
two exponentials relative to the untwisted scalars
and telescope the output at $t$. This proves the
two estimates with $2^{-N/4}$, uniformly for
the finite set of sector data. No evaluation of
the extensive exponential was made at $s_*$.

In every such sector it follows that

$$
 \left\|\frac{f_t}{d_t^{\rm vac}}-
             \frac{\widetilde f_t}{\widetilde d_t^{\rm vac}}
 \right\|_\infty\le 2^{-N/4} e^{C' A_t}.
$$

For example subtract the fractions after writing
the first numerator difference over
$\widetilde d_t^{\rm vac}$ and use
$2\|f_t\|_\infty|\widetilde d_t^{\rm vac}-d_t^{\rm vac}|
/(d_t^{\rm vac})^2$ on the other term. This estimate
uses no inverse on a sector with compulsory spin slots.

## Inserting the physical observation

At fixed input fields the remaining real kernels
have identical choice rules. The derivative of
a normalized likelihood is the centered price times
minus its fixed stiffness. The price lies in $[0,2]$.
Thus the variation on one whole level $l<t$ costs
at most $C V_l|\widetilde\beta_{l+1}-\beta_{l+1}|$,
summed over copies. Telescoping probability kernels
gives cost $C V_t r_t 2^{-(N-t)}$. At common draws
the column change is the wave alone. The norm is
bounded by a common $\rho<1$ by the box residue
count and Schur, even including a full small wave
allowance. Hence the two cumulative columns to $l$
differ in operator norm by at most

$$
 C\rho^{t-l}\sum_{\substack{l\le j<t\\\mathrm{steps}}}
             |\widetilde z_j-z_j|
     \le C'\rho^{t-l}2^{-(N-t)} .
$$

The extra $C_{J_{j+1}} W_j$ is uniformly bounded
by the delays. Each alternating evaluation uses
the product of the row norms by the exterior Gram
inequality. One may take a row summed over levels
with square-summed input bounds by Schwarz against
$\rho^{t-l}$. For an array of $m$ coordinate slots
the telescope costs at most $C m$ times the largest
row error. On arbitrary tests of the retained
arguments of modulus at most one no derivative of
the test occurs. Use **the same physical numerical
insertion** at $t$ on the two outputs. This includes
the clover, inverse columns, all scalar subtractions
and all preimages with their original coefficients.
For an observation costing $e^{C V_t}$ in operator
norm with that many absolute coefficients in the
majorant, and $m\le C V_t$ additional unit coordinate
slots below it, the comparison error in reference
units is at most

$$
                2^{-N/4} e^{C'' A_t} .
$$

The bound includes the coefficient sum outside the
variation norm when the operator estimate is made
with individual suprema summed. The heat fit has
not replaced any physical input. For arbitrary
fine gauge arguments the last estimate is not used.
