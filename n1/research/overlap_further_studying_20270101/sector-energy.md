# A coercive comparison on the selected SU(2) integration sectors

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. This proves the local energy input of
[Spin Gaussian §2](../overlap_adjoint_20261205/overlap_spin_gaussian_dec25.md)
on its original lattice geometry. We keep an extra positive term
for the actual large plaquettes and noisy bonds. A threshold
$t(1+r)^6$ used only in the proof suffices. No change of the
partition, likelihoods, mass or sampling law is involved.

We use the definitions on
[pp. 36–38, 45, 110–121 of the fixed source](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf),
the predictor verification in [Frames](quaternion-frame.md) and
the kernel estimates in [Completion](gauge-completion.md).
Group chords are denoted by $u_p=r(U_p)$, $v_q=r(V_q)$ and
$n_b=r(V_bQ_b^{-1})$. Use $r=b(x)$ for the radius, $t=gS_y$,
$1/2\le t'/t\le2$ with $x,y$ as in Spin Gaussian. In particular
every fixed power of $r$ times $t$ goes to zero and
$e^{-c_Lr}=o(t^j)$ for every fixed $j$. Constants $C,c$ may
depend on the fixed type before choosing $L$. Constants $C_L,c_L$
may also depend on the selected side and the later fixed profiles.

## 1. Rows and the local claim

Use a single oriented channel, with the physical samples at
both ends and in both orientations. Denote the transported
truncated curvature rows by $e=(\sqrt{c_d}k,\ell_R^U k)$
and $e'$ at the output, $Y=\sqrt\kappa k(VQ^{-1})$.
Write $m,m'$ for the relaxed selectors of the two transported
rows, and define
\[
    w_q=(\min(1,t'/v_q)e'_{0,q},m'_q e'_{1,q}),\qquad
    (f,z)=M_R^{\bar V} w ,
\]
using multiplier one at zero. Suppress the transports and
truncation on $M,N$ in the formulas below. These rows obey
\[
      \|w\|_\infty+\|z\|_\infty\le C t,\qquad
                            \|f\|_\infty\le C L^{-2}t .               \tag{1}
\]
Indeed whenever retained, each curvature in the second
row costs at most the local threshold times
$\exp(d/r_{\rm sel})$. Choose $1/r_{\rm sel}$ smaller
than the native row decay, before $L$. Apply the mixed
row sums in Completion §4. This works on arbitrary real
fields including the sampled branches.

Use $\sigma_f(u)=c_d u^2/2$ up to $t$ and $b_f tu$ above,
with $\sigma_c$ defined using $c'_d,b_c,t'$. In each case
$0<b_{\rm level}<c_{\rm level}/16$ is fixed before $L$.
With inner products local at the row index, use the six
summands
\[
\begin{aligned}
 F&=\sigma_f(u)+m|e_1|^2/2-f\cdot e+|f|^2/2,\\
 B&=\kappa n^2/2-z\cdot Y+|z|^2/2,\\
 D&=w\cdot e'-|w|^2/2-\sigma_c(v)-m'|e'_1|^2/2,\\
 I&=w\cdot(M^*(e,Y)-e'),\\
 P&=|Nw|^2/2,\qquad
 J=w\cdot(1-M^*M-N^*N)w/2.
\end{aligned}                                                        \tag{2}
\]
The sum over all anchors is the truncated input base plus
noise minus the truncated output base. The linear terms
cancel by the actual adjoint, and $J$ cancels the remaining
quadratic discrepancy without a flat identity. Retain separately
the signed differences of the two full and truncated base
squares with their original selectors.

Seeds are the selected large fine and noise profiles and the
actual sites of output flags. Count each type at its physical
location, using all projected incident vertices. Join seeds
within $20r$. For a component $A$ let $H_s(A)$ denote its
incident neighborhood of radius $sr$, and sum (2) at oriented
anchors in $H_2(A)$ to obtain $E_A$. Require through $H_5(A)$
one actual pair of fields and all common choices, the actual
flags, and the profile implications
\[
 \begin{array}{c|cc}
          &\text{listed}&\text{unlisted}\\ \hline
 p & u_p\ge\delta t& u_p\le 2\delta t\\
 b & n_b\ge Wt     & n_b\le 2Wt .
 \end{array}
\]
Here $0<\delta<1/2$ is fixed before $L$ and $W=W_0$ after.
Then for sufficiently large $L$, then $W$, then delay,
\[
 E_A\ \ge\ c_L\left[t^2 |A|+
            t\sum_{p\in A,\ u_p>t}u_p+
               \sum_{b\in A}n_b^2\right].                           \tag{3}
\]
The last sum is only over noise seeds. Each truncated
factor has fine length at most $\lfloor r/10^5\rfloor$
before products and the selector radius is bounded by
$C(1+\log(2/t))$ in native units since the chord is at
most two. Fewer than ten factors and bounded predictor
boxes enter each row of (2). Thus at late delay all
numerical data lie within $r/50$ of the anchor. Any
large input used there, including any selector witness,
is in $A$ and has its own positive row in $H_2(A)$.
This observation also applies with an extra $0.8r$ in
place of $r/50$ and any fixed number of bounded shifts.
All distances use the incident convention in decisions,
with bounded changes only in the estimates. There are at
most $C_L(1+r)^4 |A|$ assigned anchors. No condition beyond
the indicated neighborhood is required.

## 2. The positive terms and failure of a selector

For $u\le t$ the direct part of $F$ is at least
$(\sqrt{c_d}u-|f_0|)^2/2$ by (1) of Frames. On a listed
plaquette this is at least $c t^2$ by (1) here and large
$L$. Above $t$ it is at least
$(b_f-C L^{-2})tu$. The retained transported component
is a square. On discarded rows its loss is bounded by
$C L^{-2}t |e_1|$. In the sum of these losses first
count inputs of size $>t$ by their column sums. The
others cost $Ct$ per discarded row. Each such row has a
witness $u_p>t$ at distance below
$r_{\rm sel}\log(u_p/t)$, so for each witness at most
$C(1+\log(u_p/t))^4\le C' u_p/t$ rows can charge it.
The total loss is at most $C L^{-2}t\sum_{u_p>t} u_p$.
This argument uses a native column and a native count.
Replacing them by the $L^4$ fine volume per coarse cell
would invalidate the estimate. Likewise $B$ is at least
$(\sqrt\kappa n-|z|)^2/2$, hence at least $c n^2$ on
noise seeds for large $W$.

In $D$ the second component cancels identically. By the
SU(2) identity (1) of Frames its remaining value is
\[
      c'_d(\alpha-\alpha^2/2)(v^2-v^4/4)-\sigma_c(v),
          \qquad\alpha=\min(1,t'/v) .
\]
It is at least $-Ct^4$ for $v\le t'$, at least
$c'_d t'v/4$ for $t'<v\le1$ and at least $-b_c t'v$
for $v>1$. For the middle bound use $1-v^2/4\ge3/4$.
Each output flag has a witnessing incident square above
$t'$. There are at most four flags per such square.
Thus the middle range pays for its flags. The high range
will be charged using the fine and noise surplus.

## 3. Summing the two field-dependent errors

Put $h=t(1+r)^6$. Mark an assigned coarse anchor for this
estimate if an input $u_p$ or $n_b$ exceeds $h$ within
$0.8r$. Let $m_h$ be the number of such distinct inputs
in $A$. There are at most $C(1+r)^4 m_h$ marked coarse
anchors. By (5) of Frames each $v_q>1$ has such a witness
in its own comparison box when $C_L h<1$. Each witness
is used by only $C$ such boxes.

At an unmarked anchor take a box of radius $0.6r$. All
required output plaquettes on it have size at most
$C_L h$ by (5) of Frames, including room for the
comparison boxes. A coarse axial gauge on it gives
coarse links within $C_L r h$ of one. Extend constantly
through the fine cells. By (6) of Frames the fine links
on the inner radius $0.4r$ obey the same bound. This
uses the physical tree slice, fixed relative crossing
orientations and the same bond samples. All required
predictors are on the analytic branch. Extend the
inner logarithms by zero. The linear part of $I$ inside
the pairing with $w$ now vanishes for the full flat rows
by (5) of Completion. Use this identity on the extended
logarithms only. Dropping long paths costs $C_L e^{-c_Lr}$
by the absolute tail bounds. A change of a path transport
from its flat value costs at most the sum of the individual
link deviations, with the extra length absorbed by the
exponential rate. The remaining Taylor errors in curvature
and noise are quadratic in $C_L r h$, by fixed-patch
analyticity. For $J$ the flat operator itself vanishes on
every doubled coordinate by Completion §4. Thus there is
no need to differentiate or linearize a hard selector in
$w$. These observations give
\[
 |I|\le C_L t((r h)^2+e^{-c_Lr}),\qquad
 |J|\le C_L t^2(r h+e^{-c_Lr}).                                     \tag{4}
\]

On the marked rows, sum absolute entries. The losses
from $I,J$ and $D$ for $v>1$ together are bounded by
\[
 C L^{-2}t\sum_{u_p>t}u_p+
 C t\sum_{n_b>2Wt}n_b+
 C_L t^2(1+r)^4 m_h .                                                \tag{5}
\]
For $M_f^*e$ the sum over the coarse row positions first
uses the **row** of $M_f$, followed by the native column
of $\ell$ or the direct entry. The noise contribution
uses the row of $M_n$. For $e'$ use the native column of
$\ell'$ or the direct entry and then (5) of Frames.
The comparison boxes have bounded multiplicity before
$L$, so the same two leading sums result, also for $D$.
All smaller inputs have total effect $C_L t^2$ per
marked anchor by absolute summation, including the chosen
$W$. The defect $J$ has this last bound directly. The
square $P$ is nonnegative on every branch.

Take $L$ large enough to absorb the $C L^{-2}$ costs
in §§2–3 and then $W$ large enough to absorb $Ctn$
on $n>2Wt$. Reserve a fixed fraction of the remaining
positive sums for the right side of (3). Each input
above $h$ still contributes at least $c t h$. The last
cost of (5) divided by $t h m_h$ is at most
$C_L/(1+r)^2$ when $m_h>0$. There is also room for all
the flags witnessed by these inputs, by bounded reuse.
Finally (4) and the losses at $v\le t'$ together cost
at most
\[
   C_L |A| \{(1+r)^{18}t^3+(1+r)^4 t e^{-c_Lr}\}=o(t^2)|A|.
\]
This proves (3) before averaging over channels. A
differentiated smooth partition profile at fixed hard
links uses the very same thresholds on the support
of its derivative. No summability of an inverse seed
probability was used.

## 4. Affine removal and the complex weight

Freeze non-tree coordinates within $10r$ of a seed and
select affine rows by potential incidence to an active
coordinate, including every endpoint option in the
truncated numerical rule. Consequently their anchors
are at distance at least $9.9r$ from the seeds. In
particular subtracting those squares removes no term
from (3). On their numerical patches flags are absent,
and on every intact sector the predictors and frozen
increments that enter the rows use their genuine good
formulas. The larger selection and support tests are
still required. A formal selection alone gives no lower
bound (3).

Consider the annulus outside $H_2(\Sigma)$ through
$H_D(\Sigma)$ for fixed $D\le200$, or a larger fixed
$D$ if every hypothesis set is extended accordingly.
Keep all the sector conditions through $H_{D+5}$,
including actual output flags and the broad chart
where used. All numerical patches are free of seeds
and both selectors are one. Formula (6) of Frames
bounds each needed relative logarithm by $C_L t$.
Thus the broad plateau and the compact frozen extension
of [Windows](window-floor.md) agree with the physical
coordinates by choosing their constants large after $W$.

On a selected fine row $F$ dominates $|e-f|^2/2$.
Replace its curvature by its constant and linear terms
at $\bar V$ in the relative coordinates. The absolute
error of the vector is $C_Lt^2$. Indeed every copied
plaquette is trivial or an oriented coarse square up
to a change of basepoint, by counting cell crossings
in the two directions. Its curvature is $O(t)$.
Taylor expansion of the four links costs $C_Lt^2$,
and replacing a transport by its copied value costs
at most $C_L t$ times path length multiplying this
size-$O_L(t)$ curvature. The exponential row bounds
pay the length. For noise use $B\ge |Y-z|^2/2$.
In a fixed patch gauge, $V,Q_b(\bar V)$ are each
$O_L(t)$ from one. For $Q(s)=Q_b(U_{\bar V}(sa))$,
$X=\dot Q(0) Q(0)^{-1}$, the derivative of
$k(V Q(s)^{-1})$ is the imaginary part of
$-V Q(0)^{-1} X$, differing from $-X$ by
$O_L(t|X|)$. The remaining Taylor error is $O_L(t^2)$
on the chosen branch. These are precisely the affine
rows with the original subtractions retained. Since
the vectors themselves are $O_L(t)$, each subtracted
squared norm costs at most $C_L t^3$ in the lower bound.
Unselected fine and noise rows are nonnegative.

Use (4) with $h=C_L t$ on the seed-free neighborhoods,
the first range of §2 for $D$ in (2), and $P\ge0$.
At most $C_L(1+r)^4|\Sigma|$ positions occur. Thus the
annular loss after subtracting the selected halves of
squared norms is bounded by
\[
             C_L(1+r)^6(t^3+t e^{-c_Lr})|\Sigma| .                    \tag{6}
\]
This proof uses only local inequalities, so the same
estimate holds on the disjoint assignment to any merged
collection with its own seed count. A site lying in
several neighborhoods is counted once in the energy.

For the actual complex coupling put $a_0=\Re\beta$,
$y/2\le a_0\le2y$ and $|\beta|\le C y$. Real gauge
values are used throughout. Even charging **both**
terms of (6) with $|\beta|$, the annular loss relative
to $a_0t^2$ per seed is at most
\[
          C_L(1+r)^6(t+e^{-c_Lr}/t)\longrightarrow0 .
\]
Thus (3) and (6) leave a suppression
$\exp(-c_L S_y^2|\Sigma|)$ before any additional factors.
Fixed polynomial costs per seed in $y$, and exponentials
of any fixed polynomial in $1+r$ per seed, preserve such
a bound with a smaller constant since $S_y^2$ dominates
all those logarithms. The same is true after a fixed total
number of derivatives of the smooth factors on their
intact supports, with the stipulated normalized direction
weights charged separately. On compact good charts the
fixed-order derivatives are bounded before the relative
cutoffs. A profile costs at most a fixed inverse power
of $t$, a finite path contributes a power of length,
and the fixed-order product rule contributes a polynomial
in the number of assigned rows. The hard predicates and
sample decisions are held fixed. The long tails of the
base, the occupied comparison factors and the integration
of the exterior components remain separate from this
local energy estimate.
