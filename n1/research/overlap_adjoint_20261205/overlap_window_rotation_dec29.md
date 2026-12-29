# Finite gauge-covariant rotations with summable loss

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 29 December 2026 UTC.
[Input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e2fc2681774adf8dee2a0175cefb03b0f4b91b61).

Use [Square (1)–(7)](overlap_window_square_dec29.md) and its
inputs on the original increasing schedule. We keep the length
ratios and all order, mesh and delay requirements of
[Step §1](overlap_schedule_step_dec26.md) and
[Interval §§1–2](overlap_window_interval_dec28.md).
Finite additional constants are included before the choices
of delay. In the notation of Step, $C_j$ is fixed before taking
$L(j)$ large and $C'_j$ can use that ratio and the neighboring
data. Here $j$ on these two constants labels the incoming order,
while $i$ labels a level. The result uses the same hypotheses
of [November §§7–9, 16, 48 and 118–120](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
as the following estimates.

* [Covariance §§1, 4](overlap_deletion_covariance_dec28.md),
  [Paths §2](overlap_deletion_paths_dec28.md),
  [Elimination §§1, 4](overlap_window_step_dec25.md),
  [Kernels §§2, 4](overlap_order_kernels_dec26.md).
* [Tangent §§1–4](overlap_window_tangent_dec28.md),
  [Green §3](overlap_deletion_green_dec28.md),
  [Isometry §§1, 2](overlap_window_isometry_dec28.md).
* [Integrand §§1–2](overlap_occupied_integrand_dec24.md),
  [Stationary §§2–3](overlap_occupied_stationary_dec24.md),
  [Common §§1–2](overlap_schedule_common_dec26.md).

## 1. The two variables in the correction

Fix $i+1\to i$ and use $L=L_{i+1}$. At fixed offset and path
order in Interval §2, the boxes $x=Ly+u+r$ partition the fine
sites. The row at $y$ has entries $L^{-5/2}P_x$ on its cell,
where $P_x$ transports $x$ to the coarse frame. The adjoint
multiplied by $\sqrt L$ takes a normalized constant wave to
a normalized constant wave at identity. In the derivative of
the copied amplitude the entry is $(P_x^\dagger)_1$.

Use $a,B$ for the fine and coarse link tangents, $\phi_y$ for
the derivative of the actual frame at the root (including its
link-dependent part). On Lie algebra arguments the action on
color is the adjoint action. We use the rooted frame, so that
$(P_x^\dagger)_1=(P_x^\dagger)_1(a,0)-\phi_y$. For one positive
direction let $Qa$ be the sum on the straight fine path of
length $L$ from $Ly$ to the next root. This $Q$ reads the chord,
independently of the Gaussian predictor. With $d$ the forward
difference on the indicated lattice, the derivative of the
framed chord is $Qa-d\phi$. Thus $B-Qa+d\phi$ is the derivative
of a closed path based at $y$, the coarse link times the
inverse framed chord.

At each level use the bare open response $G$ of Square §4.
For Fourier momentum $k\ne0$ it obeys
$$
   G(-d v)=\operatorname{ad}v,\qquad
   \|\partial_k^l G(k)\|\le C_l |k|^{-1-l}.
                                                                    \tag{1}
$$
The first identity follows by differentiating the two gauge
rotations of $K$. On removing the right pole, the left rotation
gives $\operatorname{ad}v$ and the right rotation has an inverse
at shifted momentum times a vanishing right inverse. The second
bound follows from Green §3 at bare width one or by the inverse
derivative rule in Square §3. In particular $G$ is real in the
paired coordinates, preserves the two chiralities and commutes
with global color rotations in the equivariant sense. At zero
one may omit its value in cover integrals.

The required change of the adjoint derivative from the original
one is
$$
\begin{aligned}
 \Gamma_x
 &=G_{i+1}(a)_x-G_i(B)_y-(P_x^\dagger)_1\\
 &=\big[G_{i+1}(a)_x-G_i(Qa)_y-(P_x^\dagger)_1(a,0)\big]
                      -G_i(B-Qa+d\phi)_y .                        \tag{2}
\end{aligned}
$$
The equality holds away from zero cell momentum. In the bracket
a fine gradient $a=-d v$ has $Qa=-d(v_{L\cdot})$ and
$(P_x^\dagger)_1(a,0)=\operatorname{ad}(v_x-v_{Ly})$.
Hence the bracket annihilates fine gradients. This calculation
also fixes the sign of the frame term. The second argument in
(2) is needed when the two gauge fields fluctuate separately.

## 2. A finite stencil

Take $R$ the largest power of three at most $(\log x_i)^{3/4}$.
It divides the coarse side $n_i$ by Step §1 since $n_i$ is
32 times a power of three and $n_i\ge b_i^2$. Set
$\rho=R^{-7/8}$. In the cell zone, with cell momentum $p$, use
a real even smooth cutoff zero for $|p|\le\rho$ and one for
$|p|\ge2\rho$, with derivative bounds $C_l\rho^{-l}$.
Multiply **both** terms in the second line of (2) by this
same cutoff.

For a fine wave of momentum $k$ the cell momentum is
$p=Lk$ modulo $2\pi$. Apply the bracket to
$d^*\lrcorner(d\wedge a)/|d|^2$, where $d$ has components
$e^{\mathrm i k_\nu}-1$, the metric is the Euclidean link
metric and the contraction uses its conjugate. This changes
nothing by (1). The multiplier on fine curls, for each cell
position, now has derivatives of order $l$ bounded by
$C'_{j,l}\rho^{-2-l}$. Indeed away from the removed aliases
$|k|\ge\rho/L$ in centered representatives, and the chord,
path and residue phases have fixed finite order bounds.
The same estimates hold for the second multiplier in coarse
momentum, with one fewer inverse power of $\rho$. The fiber
description on the fine torus uses ordinary periodic fine
symbols at the fixed output cell. Relabeling aliases does
not produce a discontinuity.

Keep Fourier coefficients through distance $R$ in the respective
lattice units. Integration by parts 128 times on a longest axis
bounds the absolute tail of each multiplier by
$$
        C'_j R^4\rho^{-2}(R\rho)^{-128}
               \le C'_j R^{-10}.                                 \tag{3}
$$
The retained sums with any fixed number of moments are at most
$C'_j(1+R)^{C'_j}$. The resulting linear stencil differs from
the cutoff times $\Gamma$ in operator norm on each cell fiber
by at most $C'_j R^{-10}$. The same cutoff on the two terms
was essential for this statement with the combined symbol.
All constants in the finite derivative argument are permitted
at fixed ratio, regardless of the regularity order used later
for marked coefficients. The 128 derivatives here are of the
bare Fourier symbol and finite paths.

To realize the stencil use the actual fine plaquettes and framed
coarse-chord loops, with their real Lie logarithms smoothly cut
off as in Isometry §2, transported to the same base. The frames
are the ones in the original sampled paths. For the fine curls
use the orientation of $d\wedge a$. The linear terms are unchanged
because the logarithms vanish at identity. Real position kernels
and the two paired spin structures are retained by Fourier
truncation, or by projecting onto these real subspaces, which
preserves the estimates. The resulting matrix at each child
is zero at the flat point. Its linear term will be denoted by
$\Gamma_x^R$.

## 3. An exact sampled isometry

Partition the coarse sites into cubes of side $R$. Average over
the $R^4$ translates. Each cube determines a block of its
$L^4 R^4$ fine children at the fixed sampled offset. Choose a
common frame per block and transport the child spin and color
spaces there using the signed lifts and the actual links. Read
the matrices of §2 in this frame and subtract their arithmetic
mean on the block. Write $J$ for the constant column on the block
divided by $\sqrt{L^4 R^4}$ and $\Delta$ for the column of the
mean-subtracted matrices divided by the same number. Then
$$
 J^\dagger J=1,\quad J^\dagger\Delta=0,\quad
 W=\Delta J^\dagger-J\Delta^\dagger,\qquad
 W^\dagger=-W,\quad WJ=\Delta .
$$
Use the rotation
$$
        (1-W/2)^{-1}(1+W/2)                                       \tag{4}
$$
in the fine spaces after taking the original sampled adjoint.
Undo the common frame. On any block failing the common guard,
take the identity in (4) throughout that block. The guard
includes every path and restoration read, with the good
rectangles, bond tests and incident stencils of Isometry §2.
There is a fixed enlargement of the old local test region since
$C'_j R/b_i$ tends to zero after delay. Keep the old branch of
the original row on failures. No predicate is differentiated.

For real links (4) is unitary, including on all successful draws
outside the stationary calculation. The inverse in (4) has norm
at most one. Its first derivative at zero in the full expression
(4) gives $W_1$. Derivatives on the change of frame acting on
the identity cancel. Thus at identity the change of the copied
amplitude is exactly
$$
            \Gamma_x^R-\mathrm{Av}_{\rm block}\Gamma^R .            \tag{5}
$$
The mean removed here is across many cells. Removing the mean
in a single cell introduces an error even as the stencil
radius increases.

Every sample retains the squared row norm identity $L^{-1}1$,
and the average $T_i^0$ has norm at most $L^{-1/2}$ in counting
coordinates on every draw. The identity holds before taking
any average over gauge histories. The samples carry the same
translated coarse and fine gauge laws as the original matrices.
The spin signs belong to the paths between endpoints and cancel
on based loops. Shifting across a seam changes all representatives
of a block by the common spin transition after the prescribed
individual endpoint signs. This is conjugation in (4) and
gives the correct change on the open indices. There is a unique
short lift for each whole added block, by the side condition.
The shift average is translation covariant and uses only
polynomially many local choices. The averaged value at flat
links is $S_i$ at flat links. The averaged jets on the cover
are computed by the same shifted partition with that $R$.

For later use write $T_i^0$ as $S_i$ plus a correction.
A single root of the latter has displacement and read radius
at most $C'_j R$ in fine units, including the fixed ratio in
this constant. At fixed output or fixed input its sums of
absolute derivatives through order eight in ordinary link
coordinates cost $C'_j(1+R)^{C'_j}$. Indeed each loop and frame
has polynomially many arguments, with that bound for the
individual path products, and a differentiated inverse in (4)
is a finite sum of products of these derivatives with inverses
of norm at most one. The block dimension is polynomial. On
the common weak chart the correction in value and through six
normalized derivatives has the extra factor $x_{i+1}^{-1/2}S_{i+1}$
up to the powers of $1+b_{i+1}$ from the prescribed test
directions, with $S_{i+1}=\exp((\log\log x_{i+1})^2)$ here
the radius factor of Step. For the value use vanishing at
identity and the radial segment in a common frame. Every
positive derivative already has one weak factor. On a deleted
test use the smooth extension with the original mask as in
Integrand §2. In a complex Taylor calculation extend the real
coefficients in the local coordinates. Small complex arguments
with the same polynomial shrinkage keep (4) in its convergent
inverse disk. No unitarity of a complex extension is needed.

## 4. The size at one step

Use $p$ in the coarse cell zone and normalized Lebesgue measure
there. For a fixed residue and sample the symbol of $\Gamma$
on independent inputs $a,\phi,B$ is bounded by
$C'_j(1+|p|^{-1})$ by (2). At a conditional step $B=0$ the
covariance in these coordinates is bounded by $C'_j$ on
each fiber. One may use a fixed root slice or the joint
completion by Paths §2, since the difference of the two
derivatives is invariant under fine gauge changes. In
particular the spectral covariance of $\Gamma$ is bounded by
$C'_j(1+|p|^{-2})$.

For a stationary lift of a coarse input the symbol of $\Gamma$
as a function of that input is **bounded** by $C'_j$. To see
this, use the centered analytic lift of Covariance §4. At cell
momentum zero the constant Fourier component of the fine
potential for input $B$ is $B/L$. Indeed the minimum in
Elimination (2) is zero for this input. The fine curl vanishes,
so the periodic cell field is its mean plus a gradient, by
Fourier decomposition. The rooted predictor on the gradient
is a coarse gradient and vanishes at this momentum. On a
constant it is $L$ times that constant by the straight-link
average and cancellation of the frame ends. Equivalently this
last identity follows from the rooted gradient law on an
affine site field. The bond residual is zero. Analyticity then
gives the principal coefficient $B/L+O_j(|p|)\|B\|$ for the
nearby wave. Green (3) at $p/L$ on $B/L$ and at $p$ on $B$
has identical leading term. The extra residue phases differ
from one by at most $C'_j |p|$. All other fine aliases stay
off their pole near $p=0$ and the path and frame derivatives
are bounded. This proves the asserted cancellation. Both
$\Gamma$ and its finite realization on the lift annihilate
coarse gradients by the endpoint laws.

Here is the covariance bound for an input which has already
been lifted through an arbitrary number of steps. On link
fields modulo gradients let $K_f,K_c$ denote the classical
gauge Hessians of Elimination §1. Work away from the zero
frequencies and their finitely many folded copies at the
given depth. For the stationary linear lift $A$,
$$
          A^\dagger K_f A\le K_c,\qquad
          A K_c^{-1}A^\dagger\le K_f^{-1}.                           \tag{6}
$$
The first inequality drops the nonnegative bond square at
the minimum. The second is the contraction of
$K_f^{1/2} A K_c^{-1/2}$ in the opposite order, using the
induced map on the quotient. The projected conditional
covariance on fine transverse links is bounded by $K_f^{-1}$
as well. For a transverse dual test maximize twice its
pairing with the slice field minus the conditional quadratic
form. Discarding the bond square and allowing all fine fields
bounds this maximum by the transverse inverse form. This
proof is in counting units on both spaces and uses no site
density conversion in (6). Apply (6) successively. The
covariance bound at level $i$ is therefore the inverse of
its own classical Hessian, with no product of constants.
The latter has norm at most $C'_j |p|^{-2}$ on the
transverse space by [Gauge §2](overlap_window_gauge_dec25.md).
Domination of quadratic forms suffices even for a field
which is translation invariant only under a coarser
lattice. In particular all variance estimates below can
use the dominating translation-invariant covariance. For
the finitely many folded null frequencies use the cover
limit first, as in Square §3.

In both cases the omitted ball in §2 costs at most
$C'_j\rho^2$ in mean square by radial integration. The
Fourier tail costs $C'_j R^{-20}$ by (3), since the
inverse quadratic singularity is integrable. For the mean
of the exact $\Gamma$ on a block first average residues
by convexity. For each residue the normalized average of
the $R^4$ translates has multiplier $\widehat w$ of modulus
at most one, with $\int|\widehat w|^2=R^{-4}$. Therefore
$$
 \int |\widehat w(p)|^2(1+|p|^{-2})\,
                \frac{d^4p}{(2\pi)^4}
 \le C R^{-2}+(1+R^2)R^{-4} .
$$
Split at $1/R$. Jensen's inequality pays the error of
replacing this mean by the finite one. Thus the root mean
square error of (5) from (2) is at most
$$
                C'_j R^{-7/8} .                                   \tag{7}
$$
The estimate is for the sampled column and includes the
removed mean. No covariance between adjacent children was
discarded.

## 5. All finer levels for one conditional fluctuation

Let the fluctuation be at $s+1\to s$. For $i>s$ there is a
second estimate for the error in (7). On the stationary lift
the entire multiplier of the error from $B$ has norm at
most $C'_j$ in site mean square. For the exact stencil this
is the bounded symbol proved in §4, with unitary Fourier
transformation in the cell coordinate and averaging over
fine residues. For the finite stencil use its equality to
the cutoff times that symbol up to (3), the bounded lift
and the orthogonal subtraction of block means. This
operator bound does not require a bound on the covariance.

Use the centered representative successively. Changes of the
intermediate gauges change neither derivative discrepancy in
(2), (5) nor its copy to finer sites. The absolute row bound
for the stationary fine potential in Covariance §4 is
$C_j/L(j)$. Choose these pre-ratio requirements to make it
at most $1/8$. Minkowski's inequality at a single site shows
that the supremum of the root mean squares of the propagated
links decreases by this factor at each subsequent lift.
The initial conditional supremum is at most $C'_{J_{s+1}}$.
Consequently for $i>s$ one may use the smaller of (7) and
$$
                  C'_{J_{i+1}} C'_{J_{s+1}}\,8^{-(i-s-1)} .          \tag{8}
$$
The initial slice can be changed before this estimate by
Paths §2. Only the potential, not the frame, is propagated
as the prescribed coarse field of the next step.

Include the finitely many constants of (7)–(8) for each
order in Step (3). In particular they are bounded by
$(1+\log\log x_i)^{1/10}$ at the input step after delay.
We may require $x_{i+1}\le2x_i$. For
$0\le i-s\le\lceil 2\log\log x_s\rceil$ sum (7), using
$R\ge(\log x_i)^{3/4}/3$. The result is at most
$$
     C(1+\log\log x_s)^{11/10}(\log x_s)^{-21/32}.
$$
For larger $i-s$ sum (8), using
$\log x_i\le\log x_s+(i-s)\log 2$. The result is at most
$C(\log x_s)^{-3}$. Flat copies preserve site means, including
on changing ratios. The triangle inequality in Square §4
therefore proves, on either Weyl block,
$$
 \boxed{\displaystyle
  0\le u_s-2(b_{X,s}+\delta_s)\le C(\log x_s)^{-5/4},\qquad
  \sum_{\substack{s<N\\\mathrm{steps}}}
      \frac{u_s-2(b_{X,s}+\delta_s)}{\beta_{s+1}}\le C'.}             \tag{9}
$$
Indeed $21/16>5/4$, $\beta_{s+1}\ge x_{s+1}/2$ by
[Weights §1](overlap_deletion_product_dec28.md), and $x_s$
increases by at least a fixed positive number per step.
The series of $1/(x_s(\log x_s)^{5/4})$ is bounded by
integral comparison. All bounds are independent of the
final depth. No upper limit on plateau lengths was used.

Equation (9) compares conditional Taylor readings. The actual
marked recursion still has to propagate the stationary terms
of the new rows and control the higher-order errors.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
