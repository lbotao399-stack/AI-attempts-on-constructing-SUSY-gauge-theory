# Absolute estimates on the actual changing history with all output slots

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D04.2, D07.2 and D10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **79fbd58a98704d0e04189e772203e37ee72efb4e**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
The shared sampling is that of November Proposition 118.6
and Lemma 118.7, pp. 954–955. We use their order of
integration and the exterior substitution of Chain (2)
on the auxiliary rows of Retained §1 and Variation §2,
now with the columns, ratios and waves of Integration.
The measured ternary trees keep their own rows.
In particular, the ket has not been
divided by its empty component. We prove the estimate
needed before multiplying it by a retained local word
in Scope §3.

* [Scope §3](overlap_schedule_scope_dec26.md)
  **b473b4ab79401a42ab3d7c08d5f9fda35616388e**.
* [Integration §§1–4](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Common schedule §§1–4](overlap_schedule_common_dec26.md)
  **c07cdcd69795530093b3566ba10ce8640ca61923**.
* [Columns §§1–3](overlap_schedule_columns_dec26.md)
  **0af3494e8e99bbc22130965f8848da43fbe0af50**.
* [Products §§3–5](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Reflection §4](overlap_schedule_reflection_dec26.md)
  **beb174559c379ad9e4ffc9b8e89671e49aeee1ba**.
* [Limits §2](overlap_schedule_limits_dec26.md)
  **6cb1cb6755310124994ad9b99596bf95b2c66336**.
* [Fixed marks §§2–4](overlap_order_marks_dec26.md)
  **8f15ec7cbb92f9f578b34d0b69d17cec24aed34b**.
* [Local (1)–(3)](overlap_division_local_dec24.md)
  **4eaabd8fabdb19f3d377fe7701b94e11e091efe7**.
* [Sites §§1–5](overlap_division_sites_dec24.md)
  **7f037e7b00c8360ffa27dfb527c7d95d375278cd**.
* [Retained (1)–(5)](overlap_division_retained_dec24.md)
  **59e21bc5fe4d4585840a014a9160bcfbcc16b8d2**.
* [Variation §§1–3](overlap_division_variation_dec24.md)
  **f6e9d24b8419e44b639dad8bb11cff2326f6cebb**.
* [Square §§1–3](overlap_division_square_dec24.md)
  **d9abbdc1ba3f43b8fa719d4d302433128f12b480**.
* [Moving §1](overlap_division_moving_dec24.md)
  **b5982635eb9b6684ffd25ef458cc7a617da4b343**.
* [Conditional §1](overlap_division_conditional_dec25.md)
  **4d84092270ce5f5e2ca81398c493a138155552e5**.
* [Chain §§1–3](overlap_occupied_chain_dec24.md)
  **c9c0d637e7553f0a75746d932f12cff6a0d4211e**.
* [Signed transfer §§1–4](overlap_antiperiodic_transfer_dec25.md)
  **1a67011c9425be742cd5cff4acbcb73e3a67962d**.
* [Saturation §§1–2](overlap_mixed_saturation_dec25.md)
  **1972710290d70692250ab243de52412510168aec**.

## 1. Statement on the fitted sequence

Use the massless measure of Common schedule (1)–(3),
including the original physical calibration, periodic
links, spin antiperiodic in every direction, trivial
center background and all admitted index components.
The side $d$ and the retained level $t$ are fixed.
First take $N\to\infty$ at this $d,t$. All physical
lengths used at $t$ are then fixed, no matter how
large the constants in the estimates at that level.
We will let $t$ increase only after controlling the
new insertions there.

Use $a=a_N$, $y=x_N$, $S_N,b_N$ of Integration §1.
In the notation of Retained §1 put
$$
 T_{I,t}=\Phi(v^{\rm hist}_{I,t};\zeta),\qquad
 d\rho_t=T_{\varnothing,t}\,d\mu/\mathcal Z .
$$
Here $I$ is a list of $m$ original centered coordinates
with their order and spin lifts. The output sources
$\zeta$ run over every spin, color and site slot at $t$.
The history contains all the gauge draws from the
original lattice through $t$, with the original gauge
weight in $d\mu$. The vector $v^{\rm hist}_{I,t}$ is
the substituted occupied ket on that history before
averaging, with the letters in $I$ ahead of the output.
$\Phi$ is its exterior coefficient representation.
Norms of these coefficients are Hilbert norms.

Fix a finite bound on the number of original
coordinates and event probes. Use $q$ distinct event
probes of Retained §2, microscopic flags or large first
noise chords, and let $\mathcal B$ require all of
them. The threshold for a noise chord may be the one
in Conditional §1 for the actual first step. Use their
positions as in Retained §2. For a coordinate at site
$v_j$ put
$$
 d_j=\min\big\{M_{t,N},\
         1+\min_{i\ne j}d(v_j,v_i)\big\}.
$$
Here the inner minimum uses all other coordinates
and events in fine lattice distance with the periodic
maximum norm. Use the cap alone when there are no
others. With $\varepsilon=10^{-9}$, $p=3/2-\varepsilon$
as in Sites and Retained, one has at sufficiently
large cutoffs
$$
 \frac{1}{\mathcal Z}\int\mathbf1_{\mathcal B}
             \|T_{I,t}\|\,d\mu
 \le C_{t,d,m,q}\, e^{-q S_N^{3/2}}
          \prod_{\substack{j\in I\\\mathrm{slots}}}
                     y^{\varepsilon}d_j^{-p} .                     \tag{1}
$$
In particular $\|\rho_t\|_{\rm TV}\le C_{t,d}$,
where total variation integrates the norm before
any gauge average. One can also use the same bound
for any measurable norm-one evaluation depending on
the entire history. No statement here is uniform in
the number of original probes. There is no such
restriction on the choice of output coefficient at
the retained level.

## 2. Constants and a single marked step

Enlarge the finite lists of Integration (3)–(4) and
Common schedule §1 before choosing the plateaus.
All constants of the next estimates referring solely
to one incoming index $j=J_{s+1}$ and its neighbors
are taken in the order of those notes. Write $L=L_{s+1}$.
For a prescribed output cover reserve $A>2$ include
the requirement
$$
              C_j L^{-3}\le \tfrac12 L^{-3+\varepsilon} .          \tag{2}
$$
Here $C_j$ is the pre-ratio constant for the
one-occurrence bound of Columns (2) at weight three,
including a fixed change in the cover reserve.
Choose this for the two possible outputs. For the
odd and even bounds of weight $7/2$ and three
respectively also require $C_j\le L^{1/10}/2$,
increasing $L(j)$ if necessary. These are lower
bounds. No future ratio occurs. Keep the divisibility
of the powers of the original ratio.

The fixed-ratio list includes the constants in the
first-step derivative and noise charts below and
the sums of derivatives of the clipped first column
at a specified bond. Include the reciprocal seed
rates and chart margins. Each is finite by the
fixed-step construction at the corresponding index.
Positive powers of these constants, of $L$ and of
$h_{s+1}$ needed in this calculation are among
the finite requirements there. In particular
$h_N^2$, the first-step window sizes and $L_N$
are eventually bounded by $(1+\log\log y)^{1/10}$.
This uses the possible final wave-weight ramps as
well as the constant part of each plateau. We can
include any fixed finite number of powers of
$1+b_{s+1}+S_{s+1}$ with the corresponding
fixed-ratio exponents in Integration (4). For
bounds depending on a fixed probe count, include
all counts through $j$ at index $j$ and use the
result at the microscopic end eventually. In the
interior the estimate below for the weighted
hit is independent of the count once it is small.
The additional choices fix a single schedule at
the outset.

Use the two sums of Local (1), with cover exponents
two and one respectively, on the actual norms of
Integration. The first sum $U_i$ counts entries
carrying label $i$, the second bounds the cost
hitting a specified site. Consider even singlet
increments with the short scalar extracted by
Fixed marks (2). Include the support of that
scalar in the output sum. At a hit at most
$y^{-\,\varepsilon/2}$ the new sum with label $i$,
using exponent $A$ and unchanged radii, is at most
$$
                         L^{-3+\varepsilon} U_i .                  \tag{3}
$$
Indeed a single occurrence uses (2), since there
is no nonconstant invariant below weight three.
The leading scalar of a regular zero-field
constant has already been removed. This is a
bound at a single prescribed input, with the
sum over inputs carrying $i$ taken only once.
For two or more occurrences root at the one
carrying $i$. It is unique in a nonzero product
since the variables have square zero. Apply
the two tree sums and the restoration in Fixed
marks §3 as in Products (7). The first vertex
uses $U_i$ in place of the supremum per parent,
without $L^4$ possible children. All others
use the hit, spending the cover reserve on the
choice of a site. Moving a derivative anchor
in the output costs at most the polynomial
in the joined diameter of Columns §2. Thus the
remaining contribution is bounded by
$$
 U_i p_s
   \sum_{\substack{k\ge1\\\mathrm{additional\ occurrences}}}
                        (p_s y^{-\,\varepsilon/2})^k
 \le \tfrac12 L^{-3+\varepsilon} U_i ,
$$
after increasing the delay, by Integration (4)
and $y\ge x_{s+1}$. Here $p_s$ is a scale polynomial
as defined there. This geometric bound uses the
positive radii inside the sums and leaves all hard
predicates in place until their seed costs are
paid. Higher incoming orders bound all the
orders needed at a change of index. Formula
(3) includes the exceptional array, with no
derivative on its hard arguments.

The initial bilinear for each paired coordinate
is $F_i$ of Sites §1, with charge two modulo four.
Use the raw list on the left of both lists of
Sites §2. The extra list changes the number of
acceptance choices by a fixed factor, included
before the choice of $h$. Each isolated letter
opens with bound $C_j L^{-3/2}$ by the raw end
estimate of Columns §2, and a principal contraction
inside a single pair is forbidden by its charge.
Its input cost is at most $C h_N^2$ at unit radius.
The physical field tests are unchanged on all
branches. This proves the required first-step
linear estimate and allows the same rooted sum
for products of these pairs.

For a tested flag use its assigned seed as in
Sites §2. For a noise chord use the smooth
majorant of Retained §2 with the actual threshold
$c_*$ at the first index. Its fixed-ratio derivative
costs through the required order are included
above. Since $2W_0\tau(y)<c_*/2$ after delay
in the notation there, the small factor and all
its derivatives vanish on the support of the
added test and its derivatives. Keep the hard
arguments of the predictor at its physical seed,
before the deletion and restoration of exclusions.
The original gain has the form $\exp(-c'_j S_N^2)$
per prescribed seed. By the delay on its reciprocal
rate a fixed fraction pays the extra factor
$\exp(2S_N^{3/2})$ and every fixed-ratio derivative
and placement cost. A distinguished event therefore
leaves the gain of (3) even on the first push.
The estimates for the other roots use the decreased
seed rate. A test on the noise and one on a fine
flag may occur in the same component. Charge the
original flag and noise gains on their respective
assigned sets, once each. Distinct tests on one
and the same seed must first be merged into one
event.

## 3. Distances in the product of ratios

Use $r$ for the number of completed steps from
the microscopic end. Write the actual scale
factor $M_{N-r,N}$ also for $r=0$, when it equals
one. Take $\lambda=3-\varepsilon$ and
$\theta=3-2\varepsilon$ as in Sites. Choose the
largest $0\le l_i\le N-t$ such that for $l_i>0$
the distances to all other label sites satisfy
$$
                 d(v_i,v_k)\ge K b_N M_{N-l_i,N}
                       \qquad(k\ne i),                              \tag{4}
$$
and take zero for events. Here it suffices to
take $K=C(1+\log L_N)$ with a large numerical
$C$ depending on the cover reserve. All $L_s$
are at most $L_N$ by the schedule.

Start every pair variable with radius
$y^{-\varepsilon}$ and every event variable
with $y^{-\varepsilon}\exp(2S_N^{3/2})$.
After $r$ steps multiply its initial radius by
$M_{N-\min(r,l_i),N}^{\theta}$. We claim at that
radius the incremental cost at label $i$ with
cover exponent two is at most
$$
 y^{-4\varepsilon/5}\,
     M_{N-\min(r,l_i),N}^{\theta} M_{N-r,N}^{-\lambda}.              \tag{5}
$$
The extracted scalar of this step satisfies
the same estimate **at the final radii**. The
start follows from §2 and the bound on $h_N$,
using sufficiently large $y$ to pay all fixed
constants. For a fixed number of labels the hit
is at most the sum of their costs since every
entry contains a label. The right side of (5)
is at most $y^{-4\varepsilon/5}$, so this sum
is below $y^{-\varepsilon/2}$ for large $N$.
This avoids an estimate uniform in the label
count. No change of the schedule is needed for
the sum.

At the step ending at $r\ge1$, (3) gives the
new decay in (5). On an isolated label only the
increment of its own radius is needed, and no
isolated pair gives an extracted scalar by charge.
For a connected support of two or more labels
pay the change from the preceding radii through
the final radii. The distance to the embedded
iterated parent in fine units is at most
$C M_{N-r,N}$ by the centered block geometry.
Consequently a label with $l_i\ge r$ is separated
in output units by at least
$K b_N M_{N-l_i,N-r}/2$ from all other labels.
Traverse the cover as in Sites (6). Its balls
have radius at most $b_N$. For cover cost $n$
this gives
$$
 \sum_{\substack{i\ \mathrm{on\ support}\\l_i\ge r}}
                    M_{N-l_i,N-r}\le C n/K .
$$
For clarity, assign each label a covering center
within one radius. Follow a doubled spanning tree
of the cover in the order of first visits to the
distinct assigned centers, returning to the first.
Each displayed label forces the next leg to have
length at least $K b_N M_{N-l_i,N-r}/4$. There are
at least two centers if a displayed label occurs.
The length available is at most $C b_N n$.
The logarithm of the required increase is bounded by
$$
 \begin{aligned}
 \theta\sum_{\substack{i\ \mathrm{on\ support}\\l_i\ge r}}
      \log\!\left(L_{N-r+1}M_{N-l_i,N-r}\right)
   &\le C(1+\log L_N)n/K\\
   &\le (A-2)n .
 \end{aligned}                                                       \tag{6}
$$
Thus the spare output cover pays even for an
arbitrarily large single jump. This proves (5),
including the scalar claim. In particular the
costs of scalars extracted at different steps
are summable, since $M_{N-r,N}^{\theta-\lambda}
\le3^{-\varepsilon r}$.

## 4. The retained vector and all ranks

At fixed $t,d$ remove the real unmarked scalar
$u_t$ of Integration (5). The remaining absolute
exponential and packing sums at $t$ are bounded
by $\exp(C_t V_t)$ as in Reflection §4, where
$V_t$ is the number of sites there. This estimate
is taken after the finer integration of each
paired word. The extra exponential from the
increments and retained scalars at final radii
costs at most $\exp(C_{m,q})$ by (5) and its
summed estimate. The factor
$e^{u_t}/\mathcal Z$ is bounded at this $t,d$
by Common schedule (3) and the finitely many
scalar differences of Integration (5) between
zero and $t$. Division uses the original
normalization, including its period onset.

Use Retained (1)–(2) on the actual history.
The column at a step is real, spin blind, and
uses the original adjoint transports and their
seam signs. Thus it intertwines the paired
antiunitary. Rectangular compositions and real
wave factors preserve this property. The
complete-line evaluation at $t$ still has norm
$2^{3V_t}$. The paired identity follows by
polarization of Variation (1) with strength
one on all output lines and a separate variable
on every original line. Both factors contain
the sum over the **entire** output occupation.
Consequently a sublist of the original coordinates
may have odd length or unbalanced chirality.
For the two paired factors use the same lengths
as before the split, including all the event
positions. Conditions (4) persist on sublists.
The colors in the line evaluation are bounded
by the positive sums of Sites §5 at every link
field. Repeated individual coordinates give zero,
and a paired sublist exceeding the local exterior
dimension contributes zero there.

After dividing by the radii, multiplying the
two estimates and taking their square root, each
event costs $y^\varepsilon\exp(-2S_N^{3/2})$ and
each coordinate costs
$y^{\varepsilon/2}M_{N-l_i,N}^{-p}$.
Each event appears in both factors. Multiplicity
of the assignment is at most $2^m$. By maximality
in (4), including $l_i=0$ and the cap,
$$
 M_{N-l_i,N}^{-p}
      \le(2K b_N L_N)^p d_i^{-p}.
$$
The prefactor on the right is at most
$y^{\varepsilon/2}$ after delay. This proves
(1). In using the alternative, unrounded lengths
of (4) the sharper factor before this last
comparison remains available. No inverse of a
fermion matrix has been taken. In particular
when an original zero mode requires a prescribed
exterior factor the argument of Saturation §1
precedes the bound and that factor is retained.

## 5. A moving first column

For $B_t$ the product of the actual spin-blind
columns with waves, the counting-space Schur
bound and the bound on an individual column are
$$
 \begin{split}
 \|B_t\|&\le M_{t,N}^{-1/2}
                \exp\left(\tfrac12
                \sum_{\substack{t\le s<N\\\mathrm{steps}}}|z_s|\right),\\
 \sup_i\|(B_t)_{\cdot i}\|_1&\le C M_{t,N}^{-5/2}
                \exp\left(\tfrac12
                \sum_{\substack{t\le s<N\\\mathrm{steps}}}|z_s|\right).
 \end{split}                                                       \tag{7}
$$
Indeed the scalar probability kernel has row sum
one and column sum $L^{-4}$ before the factor
$L^{3/2}$. One centered box already has uniform
residue counts, preserved by further convolutions.
Take block norms of the orthogonal transport sums,
multiplying through the entire history before
conversion to component norms. These bounds hold
also with the shifts and lifts at a seam. By
Integration (5), $|z_s|$ tends uniformly to zero
as $s\to\infty$, since
$w_s=x_s^{-1/2}S_s/\sqrt{x_{s+1}}$ and (3) there
controls the constants. The exponential in (7)
is at most $C_{\delta,t}M_{t,N}^{\delta}$ for
every $\delta>0$, by splitting off a finite prefix
and using $L_s\ge3$. Individual step maps are
contractions with a common upper bound strictly
below one, after the original delay.

At a fine bond $e$ take a unit left derivative
at fixed later fields and choices as in Moving §1.
The first column alone depends on the varied link.
Its absolute derivative sum over both ends is
bounded at fixed index by the fixed tree lengths,
support, finite path counts and smooth clipping.
This constant and the support radius are among
the delayed data of §2. Apply (7) to the remaining
columns. For every fixed $\delta>0$ we obtain
$$
 \sum_{\substack{i\\\mathrm{microscopic\ slots}}}
                \|\partial_e (B_t)_{\cdot i}\|_1
            \le C_{\delta,t} M_{t,N}^{-5/2+\delta}.                 \tag{8}
$$
Here $L_N^{5/2}$ for the omitted step and the
derivative constant can be paid from half the
exponent allowance. Two such derivatives separated
by more than twice that first support diameter
on the same entry give zero. In particular the
column and derivative bounds needed in Moving §§2–3
are both at most $C_{t,d}a^{9/5}$ at fixed $t$.
Differentiation of the conditional gauge weight
is a separate operation.

These estimates supply fixed-count absolute bounds.
They do not yet replace a measured product by
Haar measure or bound the action of the mixed
equation row with its $a^{-1/2}$ factor.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
