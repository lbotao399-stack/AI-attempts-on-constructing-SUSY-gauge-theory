# A spectral comparison on the last constant interval of the increasing schedule

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input **7a2e18ad5f5cf2d614485362798c3d683e0e7399**.

Use the massless adjoint SU(2) half-overlap of
[Four signs §§1–3](overlap_spin_limits_dec25.md),
blob **c6e4c1918bb588a343d9d1e9d32e0a35983d266a**.
Take the actual smooth gauge collar and Wilson weight,
periodic gauge links, all four antiperiodic fermion seams,
one Majorana field, the fixed positive-exponent orientation,
angle zero, trivial imposed center and the selected common
trajectory of [Common (1)–(3)](overlap_schedule_common_dec26.md),
blob **c07cdcd69795530093b3566ba10ce8640ca61923**,
on the increasing schedule, at each fixed selected period
$d=3^i$ after its onset. All heights are on the same
original matrix, before auxiliary transfer.
All estimates below are conditional
on the indicated analytic inputs, including the assumptions
of [November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
§§7–16 and 118–120, PDF blob
**693327be07b624cd7c98344da10f6c6bab533fbb**.

* [Step (1)–(5), §§1–4](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Bands §§1–5](overlap_schedule_bands_dec26.md)
  **74bd292239c35addb62e0774ca61a0914f78a452**.
* [Stationary §§1–3](overlap_schedule_stationary_dec26.md)
  **2aed01970a66f66d323d33ed362d1e66aabe5280**.
* [Running §§1–4 and (7)](overlap_order_running_dec26.md)
  **ba6bc61899545c7db2ba84f64bdcf0d81f561da5**.
* [Weights (1) and §2](overlap_deletion_product_dec28.md)
  **3f366fb7db1eace873935771c704eee5172b7592**.
* [Mesh (1)–(3)](overlap_deletion_wave_dec28.md)
  **fd21d7e773e1489b33df07043e00ae9acc23fa50**.
* [Covariance §§1–4](overlap_deletion_covariance_dec28.md)
  **89b056b1ff0df60f4d5663dd315b5c505665f604**.
* [Green §§1–3](overlap_deletion_green_dec28.md)
  **9d63e063d0ffb3567f7f126d66a94dd990c681e0**.
* [Tree §§1, 3, 4](overlap_deletion_tree_dec28.md)
  **44dc7d9495461c004df368a0f6532156cfef6f10**.
* [Paths (1), §§2, 3, 5](overlap_deletion_paths_dec28.md)
  **3308648c375533967c902e642faf16c92fb9cc40**.
* [Comparison §§1–3](overlap_window_rows_dec28.md)
  **b11e4cf115877af6003019e9922ba34fba8ebaf1**.
* [Tangent (2)–(6)](overlap_window_tangent_dec28.md)
  **50e9ee7f6f6be6e8ea8f33d042fa987b5dd20228**.
* [Isometry (1)–(5)](overlap_window_isometry_dec28.md)
  **e5e39506ee4c2425cce3bf2e9c3134696f238e59**.
* [Residue (3)–(5)](overlap_window_residue_dec28.md)
  **e08b59dfaa21e4ccb333578842df85f11ac1c89e**.
* [Odd §§1–3](overlap_window_odd_dec28.md)
  **bece035261b49dfe6869f1fc7a34ea21c4510a37**.
* [Return §§1–4](overlap_window_return_dec28.md)
  **f1d7825d4e8fa289f9b020d3557fb16fbfb5080a**.
* [Product (1)–(9)](overlap_window_product_dec28.md)
  **4774b4c3854cf5ecaeb64a7b9c8e9f87d5cc4264**.

## 1. Which interval is used

It is not sufficient to identify the two bare ends in
Common (1) and filter one of the two retained columns in
place of the other. We work throughout on the columns
of the **increasing** schedule. The uppermost constant
part of that schedule can itself be used for an estimate.
This avoids an estimate on products of comparison
matrices across changes of order.

Here is the quantifier used in this and the next notes.
Fix a plateau of index $J\ge6$. Its entrance level, the
preceding schedule and a finite number of levels after
entrance are fixed. Choose $s$ in that initial stretch,
past the change of index. The candidate cutoffs $N>s$
range over the arbitrarily large members of the recurring
residue class in Common §1, **before** the final length of
this plateau has been chosen. Freeze the data below and
through $s$. This includes all choices of order, ratio,
wave mesh, weights and rates there, but no values of
the flowing actions or links. Through $N$ keep
$$
 \begin{aligned}
 J_k&=J,\quad D_k=J,\quad P_k=J-2,\quad R_k=J+1,
       \quad h_k=h,\quad Q_k=Q,\\
 a_k&=a_s L^{s-k},\qquad n_k=d/a_k,\qquad
 x_k=x_s+(k-s)\ell,\qquad
 \ell=11\log L/(3\pi^2),\qquad s\le k\le N .
 \end{aligned}                                                     \tag{1}
$$
Here $L=L(J)$ is a power of the original ratio.
Each step in this interval uses $m=J-1$ centered fermion
averages and $J$ gauge averages. Keep the terminal
cutoff away from the ramp of the slot weight. If a
continued parameter at $N+1$ is needed keep one more
unchanged step. This leaves arbitrary room to extend the
plateau, use the final ramp and reach the required next
residue and entrance bounds. No data in a step above $s$
depend on where beyond $N$ that ramp will be placed.

The candidate cutoffs use the actual bare coefficients in
Common (1), the fixed lower fit and its admissible
continuation. Use Common (2)–(3) after the period onset.
The construction of Common uses the lower thresholds on
the plateau lengths and the cube growth, with no upper
bound. In particular increasing the candidate lower bound
on one plateau before proceeding to the next preserves
the proof. The period $d$ can range over a finite list.
In this interval argument constants can depend on the
entire fixed data through $s$, on $J,L,h,Q$ and on $d$.
We make no assertion uniform in this list as $J$ increases.
The required onsets for the final diagonal will be imposed
before selecting one cutoff per plateau.

Write $a=a_N$, $B=B_{s,N}$ for the actual substitution
from $N$ to $s$, $A_k=e^{z_k/2}S_k$ for its steps, and
use the counting norm at every level. We prove that one
can choose $0<\theta<1$, put $u=\lceil N^\theta\rceil$,
$r=\lfloor u/2\rfloor$, and construct a comparison
$$
  T=B_{s,u} M_u V_u\cdots V_{N-1}
$$
with the following properties. The matrices respect each
Weyl space and the paired spin frames. On **every draw**
for all sufficiently large candidates one has
$$
 \boxed{\displaystyle
    \|B\|^2\le C a(1+N)^p,\qquad
    \|T\|^2\le C a(1+N)^{-\delta},\quad \delta>0 .}                 \tag{2}
$$
On the interval $[r,u]$ carrying the signed difference
one has the single-mark estimate (9) of Product with $u$
in place of its $t$. The powers and the onsets in this
note can depend on the plateau. There is no change of the
density, the true physical arguments or their incident
terms. The level $u$ is unrelated to the level at which
a physical polynomial will be installed.

## 2. Uniformity in the incoming width at fixed order

The estimates for a constant four-box column must be
checked for this use. Here are the changes.

* The fixed-order bounds come from Bands, Stationary,
  Covariance and Tree on the actual incoming bands, from
  the bare width one onward. The bounds on the regular
  matrix $(1-K)^{-1}$ and its two jets in Tree §§3–4
  use $m=J-1$ itself. The incoming centered pair has the
  principal slope $-2\mathrm i\slashed k/|k|^2$.
  For the signed one-leg computation of Residue (5)
  replace the power eight of the box symbol by $2m$.
  The other aliases still have a zero of order at least
  four per end. Their terms after amputation are
  $O_{J,L,h}(1/n_k)$ by the same argument, including
  the bounded internal mesh sums of Residue §2.
* In the sampling for Tangent take $u'$ to be the sum
  of $m-1$ centered digits and $r'$ one more independent
  uniform digit in four dimensions. At fixed $u'$ and
  order the children $Ly+u'+r'$ still partition the
  sites. The lifted path length is at most $2m L$.
  Both bounds $1,L^{-4}$ on the probability sums and
  the uniform residue count used in Tangent §3 hold
  exactly. The comparison of the fine covariance with
  the auxiliary one in that section uses only these
  folded residue bounds and the endpoint maps of
  Covariance. In particular the extra cell average at
  fixed $u'$ has the single-box Fourier bound there,
  uniformly in its translate. The frame stencil still
  has the bound $C_J L^{-4}$ in folded absolute mass.
  Green §3 supplies the same leading incoming symbol
  and bounded remainder for both chiralities. Thus
  (2)–(6) of Tangent apply with constants before $L$
  at this $J$. The curl approximation to accuracy one
  uses only the unit-covariance bound at **fixed** $L$.
* In Isometry the stationary subtraction uses the first
  two coarse jets of these same stencils. The covariant
  derivative argument and the tree expansions there
  require only the fixed-order exponential sums of
  Covariance §4. The weights of higher derivatives used
  below enter only on bounded length reads or in
  exponentially summable moments. Enlarge the guards
  once for these fixed paths and the whole last cell.
  The row normalization, the common test and its failed
  branch give exactly the same identities (1), (3).
  Paths (1) gives $b_{X,k}=U_S+C_A I/2+O_J(1)$,
  $I=\log L/(8\pi^2)$, $C_A=8$. Its mixed term in §5
  is $C_A I+O_J(1)$ with these very same paths.
  Hence the one-end difference $\delta_k$ of Isometry
  §3 satisfies
  $$
      b_{X,k}+\delta_k=\tfrac32 C_A I+O_J(1+\sqrt I)
                              \ge c\log L .                        \tag{3}
  $$
  Take $L$ sufficiently large for the last inequality.
  At this fixed $L$ both $b_{X,k}$ and $\delta_k$ are
  bounded. For $U_S$ this uses just the finite path
  length and the unit covariance bound. No bound on
  $U_S$ independent of the ratio is required.

## 3. The actual odd recursion

Use the marked norms with six normalized derivatives and
two position moments in the open comparisons. The unmarked
flow uses its full norms throughout. The restriction is
valid by Running §2 since $P_k\ge3$, $R_k\ge6$, with
two further derivatives on the fixed kernels where needed.
Use the paired coefficient space, the raw alternative,
and the two frequency reading $P_k^\natural$ of Residue
(3). In particular $P_k^\natural$ tests the modes
$\pm\pi(1,1,1,1)/n_k$. The kinetic condition of Step (2)
uses $\pi/Q$. These frequencies need not agree.

Here are details about the step estimates when an open
index is carried through this interval.

1. In Odd §§1–2 all distinguished supports meet the
   same child read and the additional fixed cell. The
   displacement of a new anchor from its parent is now
   $O_J(1)$. The cover cost of that displacement uses
   the same two moments as the marked input. The absolute
   sampling coefficients have sum $L^{3/2}$ at a coarse
   root. Hence the principal factor $C_J L^{-3/2}$ per
   open end from the integrated kernel still cancels
   on one slot. The zero reading estimate uses one
   difference of that end or a nonconstant direction,
   with $C_J/L$ as in Running §2. On long terms it uses
   the spare cover exponent. Higher odd degrees have
   at least two further open or contracted ends. Terms
   with a failed test use the actual compulsory packing
   and the small nonprincipal estimates there. Enlarging
   the fixed reads changes the fixed-ratio constants.
   It contributes no extra child count to any leading
   bound. For the flat transfer and leakage in Odd §3
   use the first bullet of §2 above. In particular the
   fixed-$L$ comparison to the flat transfer tends to
   zero, uniformly in the incoming depth, as $k$ grows.
   Choose $L$, then $h$ and the delay, for the contraction
   in Product (1). These choices use no later ratio.
2. For the returned mark the new row minus the old row
   is zero at flat links for every wave. Its stationary
   jets through degree two vanish up to the tails in
   Isometry (2). The coefficient of inverse coupling in
   Return (2) therefore still comprises the quadratic
   variation and the product of the two linear terms,
   of degrees one and three in the output slots. Keep
   the internal contraction when evaluating the latter.
   In the proof of Return §3 one can use Running (3)–(4)
   on the constant interval. To specify this application,
   start its comparison at the actual bare end and stop
   at $s$. Its one-step estimates use $x_{k+1}-x_k=\ell$,
   $q_f=\pi/Q$ with $q_f\le e^{-L}$, $Q\mid n_k$
   with odd quotient, and the lower side conditions of
   Step. The two wave copies cost at most
   $C_A e^{A\lceil L^{1/3}\rceil}
       (q_f+e^{-A\lceil L^{1/3}\rceil})$.
   The estimates use no upper bound on $n_s$ and no
   coupling fit at that level. The remainders in (3)
   of Running start at zero and contract with
   $C_A/L$ throughout. Thus its positive-degree error
   $p_k x_{k+1}^{-11/8}$ is available here.
   Alternatively the actual step bound on the unmarked
   increment is $p_k g^2$ for $g=x_{k+1}^{-1/2}$.
   Its product with a varying zero-flat mark costs
   $p_k g^3$ on the smooth chart by the extra first
   variation of the mark. Here and below a fixed
   product of scale polynomials is still denoted by
   $p_k=x_k^{o(1)}$. The argument with the decomposed
   increment retains the compensation on every changed
   test. Applying Return §4 now gives its (1) with the
   coefficient $\delta_k$ of (3).
3. Apply the reset (3) of Product at every step from
   $N$ down to $u$. The estimate in item 2, the
   contraction on the zero-reading space and the
   leakage tending to zero give Product (5), in
   particular
   $\log\|D_k^{-1}\|=-\delta_k/\beta_{k+1}
                        +o(x_{k+1}^{-1})$
   on each Weyl block. The scalar norm identity uses
   only paired inputs. On $[r,u]$ use the actual $A_k$
   and match by the left multiplication $M_u=H_r^{-1}$
   of Product (7)–(8). Its bound is uniform. Product
   (9) follows by summing the geometric tail, including
   separately the moved raw error and the other part
   sent to the third list.

## 4. Summing with the fitted waves

Use Mesh (1) on the chosen schedule. Its coboundary
telescopes on **any** subinterval, and
$\sum_{k\ge s}1/(x_k S_k^{1/2})$ is bounded because
$S_k=\exp((\log\log x_k)^2)$. The $S_k$ in this
bound is the weak-radius factor, distinct from the
measured column. Thus on $[s,v]$ the accumulated wave
$\sum z_k$ is bounded above by $C+p\log(1+v)$,
by boundedness of $b_X$ at fixed ratio and Weights (1).
The cell count proves the first inequality of (2)
also with $v$ in place of $N$ and $a_v$ in place of $a$.

For $[u,N]$ apply item 3 and (3) to the sum of
$z_k/2+\log\|D_k^{-1}\|$. Use the bound on each
block before taking the larger norm. Since $\beta_{k+1}$
is comparable to $x_{k+1}$, the uniform little-oh
costs at most half the gain after increasing $u$.
Weights (1) and (1) of this note give
$$
     \|M_u V_u\cdots V_{N-1}\|^2
         \le C\,\frac{a}{a_u}
                    \left(\frac{1+u}{1+N}\right)^\gamma
                       \quad(\gamma>0).
$$
Choose $\theta$ so small that
$\delta=\gamma-\theta(p+\gamma)>0$.
This proves (2). In particular the power gain is
available over an arbitrarily long final constant
interval even though its onset can be very late.

For a lower output level $t\le s$ use the genuine
$B_{t,s}$ on the left of both rows. Its deterministic
norm is bounded by a fixed constant here by Step (5)
and the finitely many counting estimates. This
preserves (2). It is not an identification with a
fixed-order auxiliary field from a different scheme.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
