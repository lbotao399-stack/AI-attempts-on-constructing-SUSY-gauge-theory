# Review of the breaking on the common schedule and a direct bound on the relevant spinor

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E09 and E11, with E07.2 and E12.2 inputs.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **a8f4b4412fdca3f43097c42baced9ec4b06f1275**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use §48, pp. 401–402, for the order of choices,
Lemma 116.4, pp. 931–932, for grouped powers,
and Proposition 118.6 and Lemma 118.7, pp. 954–955,
for insertion order and support. The analytic
hypotheses of the adjoint estimates below are
retained.

**Review object.** [Breaking on the schedule](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/679242063053782c7e02122ea8deba68e1107ee6/n1/research/overlap_adjoint_20261205/overlap_schedule_breaking_dec26.md)
by Claude Opus 5.6 in [PR 947](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/947),
proof blob **0992360b2935d173f30409d694a615f25f76e188**.
I refer to this version as Breaking throughout.
This is an independent different-family AI review of
the indicated proof and a replacement argument
for (16a), without a change to that file. It is
neither human refereeing nor formal verification.

* [Common (1)–(3)](overlap_schedule_common_dec26.md)
  **c07cdcd69795530093b3566ba10ce8640ca61923**.
* [Step (1)–(4)](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Rotation §2](overlap_occupied_rotation_dec24.md)
  **9b74dea22bc3b6cf0aa8807c834afbf127780494**.
* [Fixed marks §§2–4](overlap_order_marks_dec26.md)
  **8f15ec7cbb92f9f578b34d0b69d17cec24aed34b**.
* [Columns (1)–(8)](overlap_schedule_columns_dec26.md)
  **0af3494e8e99bbc22130965f8848da43fbe0af50**.
* [Products (1)–(10)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Reflection §5](overlap_schedule_reflection_dec26.md)
  **beb174559c379ad9e4ffc9b8e89671e49aeee1ba**.
* [Limits (1), (8)](overlap_schedule_limits_dec26.md)
  **6cb1cb6755310124994ad9b99596bf95b2c66336**.
* [Original current (4), (7), (9)–(16)](overlap_supercurrent_separated_dec25.md)
  **c7243f773b7215c5e43a3654569860108ad099b8**.
* [Correction (1)–(5)](overlap_complete_breaking_dec26.md)
  **5a929d45142dc5b2042a37236fb186f63c0bc7cb**.
* [Matching (1)–(7)](overlap_current_comparison_matching_dec26.md)
  **9c23f465cfcad44dbf2c060a7dcee0ae5415b5a1**.
* [Separated equations (1)–(3)](overlap_physical_current_deletions_dec26.md)
  **edab90a8a9682744de1942fb76ac6a3278f9a0cc**.
* [Translations (5)–(6)](overlap_schedule_translations_dec26.md)
  **5f988c639db34254db83b538ce41e709b3d2a66e**.
* [Joint (1)](overlap_joint_schedule_limits_dec26.md)
  **61cffc261002b5877ff8a6035100c614e8fbff8b**.
* [Volume (1)–(3)](overlap_joint_schedule_volume_dec26.md)
  **48faa6d0fc2eb97759fbc6e3de2f1ade5411e5a2**.

## 1. Scope and the first step

Keep the massless SU(2) adjoint Majorana theory
of Common, periodic links, spin antiperiodic in
all four directions, zero center background,
all saturated coefficients and one common vacuum
division. Use $N$ for the last level in the
increasing schedule, $s$ for an output level,
$M_{i,s}=a_i/a_s$ for the mesh ratios,
$L=L_{s+1}$ for a step and $j=J_{s+1}$ for its
index. Include Breaking (1) and the constants
below **before** the ratio choices on a single
instance of Common. Take the initial index
large enough for weight $11/2$. At each index
the lists of pre-ratio constants $C_j$ are
finite and include both possible neighboring
transitions. The weights $h_s$ and fixed-ratio
bounds are then chosen as in Step §1 before
placing the delays. Starting with an arbitrary
infinite set of original depths, Common selects
a subsequence at the same microscopic couplings
and spacings. A change of ratios after fixing
the selected hierarchy would require a new
comparison.

**Lemma 1 of Breaking.** Use the two equations
in Original current (9), (9a) with both charges,
and the six terms of Correction §1. At a good
site a clover and a centered parallel difference
of clovers are bounded by $C_j t_N$, also in
positive normalized derivative orders through
$J_N+1$. Here $t_N=x_N^{-1/2}S_N$ is the gauge
weight of Step §1. The Wilson force has the same
bound by compact Taylor expansion at identity
in the incident plaquettes. So does the
collar force there, including its $g^2$ factor
with $g^2=4/\beta_{\rm bare}$. Here
$\beta_{\rm bare}=\beta_N-2\kappa$ by Step
§2, where $\kappa$ is the collar slope
and $\beta_N$ includes the quadratic part
of that collar. In Original current and
Correction the unindexed $\beta$ denotes
$\beta_{\rm bare}$. The products with a
three-slot variation and one-slot trace have
extra costs bounded by constants times
$h_N^2g^2/t_N$ and $g^2/t_N$. Both vanish by
Step (3)–(4) and the bare band of Common. In
particular growth of the slot weight on a
transition is permitted. The first-order
force correction to the third reading is
$2\kappa/\beta_{\rm bare}$ by Correction (4),
so the complete multiplier on the Wilson
linearization is exactly
$1+2\kappa/\beta_{\rm bare}=\beta_N/\beta_{\rm bare}$.
Setting
the collar Hessian to zero in Original current
would give an incorrect finite-cutoff statement.

On failed tests the force is a differentiated
weight. The two Haar derivatives have bounded
transport factors. For the smooth compact
collar $w$ one uses the bound for $w'$ together
with the Wilson exponential, in units of its
maximum, retaining the startup gain of
Correction and Fixed marks. Where the collar
fluctuates near zero the plaquette is a fixed
distance from identity, and the exponential
pays any fixed power of $\beta_N$. A failed
small-field test closer to identity still has
the assigned cost $\exp(-c_j S_N^2)$ of Step.
A fixed power of $t_N^{-1}$ or $\beta_N$ there
has logarithm $O_j(1+\log x_N)$, paid by a
fraction of this gain after delay. This does
not take the absolute value of a logarithmic
derivative on the zero set.

For $D$ and the link derivative $\mathcal X D$
in the equation rows, Rotation groups
$T=1-H^2/256$ in blocks of one fixed length
$k$, with $\|T\|\le511/512$ on the support
of the gauge weight. In particular one can
take $k$ so that
$2\sqrt{12}(4k+1)^4(511/512)^k<1/4$.
The smooth truncation of each block leaves
both row and column sums below $1/2$ including
a positive length rate. It agrees to all
needed orders on the support. At a fixed
total derivative order $r$ including the force
derivative, at most $r$ blocks lose the small
factor. The cost at $n$ blocks is then bounded
by $C_r(1+n)^r2^{-n}$. This also bounds the
trace through the varied link, by summing
out from a block that saw the link in both
directions, with at most $C(1+n)$ choices.
The required derivative order is finite at
each index, including the extra derivative
for $\mathcal X D$.

Partition the chain of $n$ blocks in runs
of length at most $\lfloor b_N/(8k+8)\rfloor$.
Each run with its read balls fits a bounded
number of cover balls, including at a seam.
Thus any prescribed cover reserve $A$ costs
at most $\exp(C_k A(1+n/b_N))$. By delay,
$C_k A/b_N<(\log 2)/4$. Slot moments,
differentiated support powers and a choice of
a first failed ball cost $(1+n)^{C_j}$.
The resulting series converges with an
exponential tail. This argument also bounds
the hit sum by reading the chain from the
first hit. Filling the enclosing four-ball
would give an invalid exponential estimate.
Exactly one distinguished equation occurs.
For its failed part charge at most one extra
raw cost per failed site in addition to the
multiplicity of Products §3. These are
simultaneous charges before discarding
support restrictions. Long numerical moments
in a reading can be summed by this same
exponential bound. In particular restricting
a reading to its short part has a tail tending
to zero as $L(J_N)$ increases. These facts
give the asserted first-step cost.

## 2. One label and the classical coefficients

Use plus output spin first, and charge $-1$.
The five readings of Original current (4)
are the two coefficients $v$ on the linear
profile in $S,T$ and the three coefficients
$x$ on the constant profile in the basis
$O_1,O_2,O_3$ there. Their multiplicities
are those of Original current Lemma 2.
The absence of a $7/2$ **constant** reading
in this channel is essential. A cubic spinor
has no such $9/2$ reading in the output
representation. The maps respect the proper
signed rotations, chirality modulo four and
the spin lifts by Reflection §5. In particular
one may apply these zeros on the sum at the
given root, prior to taking absolute bounds.

**Lemma 2 of Breaking.** A singleton reads the
profile only at descendants of that root, even
if a link path extends far from it. Hence its
profile norm can use $a_s$ as in Breaking (3).
With vanishing $v,x$ expand at the child through
first order. The costs from Columns (2), after
counting children, are
$$
 \begin{array}{c|c|c|c}
    &\text{profile factor}&\text{first allowed weight}
            &\text{bound apart from }C_j\\ \hline
   1&1&11/2& L^{4-11/2}\\
   \text{linear}&L^{-1}&9/2& L^{4-1-9/2}\\
   \text{remainder}&L^{-2}&7/2& L^{4-2-7/2}
 \end{array}                                                       \tag{1}
$$
All exponents equal $-3/2$. For third profile
derivatives in the last row the direct factor
$L^{-3}$ suffices. This also proves the norm
estimate for the channel of charge $+1$ with
its single constant reading suppressed, using
Correction Lemma 2.

For a column with nonzero readings, the
constant test transports $x$ by
$L^{4-9/2} H_s$ plus $O(C_j L^{-3/2})$.
In the parent linear test the offset times
the constant can feed the lower reading only
by $L^{4-9/2-1}$, by the second line of
Columns (2). The child linear test feeds $v$
by $L^{4-1-7/2}H_s$ with error
$O(C_jL^{-3/2})$. In all five entries
$$
 H_s=(t_s/t_{s+1})(h_s/h_{s+1})\in[1/2,2].
$$
Indeed there is one curvature and one spinor,
$t_s/t_{s+1}\in[1,2]$ by the scale formula
and delays, and Step (1) bounds the other
ratio. No $b_{s+1}^2$ is lost on the linear
test. For the full column norm split off
the bounded raw representatives with these
five readings. The difference gives (1)
and the representatives cost $C_j L^{-1/2}$
by the same expansion without the reading
zeros. After inversion the resulting bound
has the form $C_j^*(1+K(j)/L)$ with $K(j)$
the bound at the input. Take the output
bound above $4\max(C_j^*,C_{j+1}^*)$ at
index $j$ before making the ratio large.
This is the descending construction of
Columns §3, including the transition
to the preceding index. Consequently
Breaking (4)–(5) hold with pre-ratio
constants. A bound proved on the unit
profile ball of Breaking (3) remains true
on the smaller ball with the weights
$\rho_s=b_s^2 a_s$ of Products. The reverse
implication was not used.

**Theorems 1 and 2 of Breaking.** Use
$\mathcal M_s$ of Breaking (4) and its
ordered products. Equation (1) gives
Breaking (10) by extracting the reading
$z_s$ and subtracting its lift at each
step. Inverting the transported readings
costs $4L^{1/2}$ at most per step. Thus
the difference between $w(\mathcal E)$
and its original reading $c_N$ in
Breaking (7) is bounded by
$$
 C_{J_N}\sum_{\substack{s<N\\\mathrm{steps}}}
       \prod_{\substack{s<i\le N\\\mathrm{steps}}}
                          (4 C_{J_i}L_i^{-1}).
$$
Enlarge constants in Breaking (1) before
choosing $L(j)$, also for the fixed
coordinate operations in (8). The last
step including the endpoint constant
costs at most $L_N^{-9/10}/100$ and every
additional factor is at most $1/3$.
This gives (11). The earlier readings in
Original current (11), with Correction (4),
give $x_3=1+o(1)$ in both equations. Taking
the ratio gives $q_N\to1$ and with $k_1>0$
one has $k_1\to1/\sqrt 2$. The first two
entries of $x$ minus $v$ therefore give
$\hat u/k_1\to(1,0)$, with the rate of
Breaking (9) including its separate
classical reading error. The same sum on
each of the six rows uses the vanishing
classical readings of Correction Lemma 1.
This proves the statement about **bare**
coefficients. Products of a fixed number
of endpoint constants are harmless.
For products over steps the separate
reason is $J_i\to\infty$ and Breaking
(1), which gives an arbitrarily small
power loss on every interval, after a
finite initial segment.

Summation by parts uses the antiperiodic
sign on both factors. The bare divergence
on $f$ is the negative of the current
on the centered profile difference. Its
linear part is $-a_N\hat u$ on the
derivatives of $f$. The remainder is a
current on profiles bounded by $C_f a_N^3$
in any fixed test order, by Taylor's
formula in the same lifted chart. This
last estimate applies for smooth $f$.
It cannot pay arbitrary powers from a
collision.

## 3. A direct lower bound for the opposite charge

Here is an independent route to (16a).
It only needs the reflected test of
Matching **in scheme 2** and the equations
at a distance. It avoids assuming that a
bare component is multiplicatively
renormalized in scheme 1.

Write $M_s^2$ for the weight-$7/2$ block
of Matching (1), with superscript denoting
the prescription, and $a_0$ for the
reference spacing of that prescription.
The transport of a raw current **summed
over sites**, with its $(h_Nt_N)^{-1}$
already included and with no factor
$a_N^4$, to the per-volume reference
vector is
$$
       a_0^{-4}(L_1^4 M_0^2)(L_2^4 M_1^2)
                      \cdots(L_N^4 M_{N-1}^2).                     \tag{2}
$$
Indeed the inverse of (2) is
$a_N^4 (M_{N-1}^2)^{-1}\cdots(M_0^2)^{-1}$
by telescoping, exactly Products (3)
in this weighted raw basis. There are
no lower readings of this parity and
no singleton scalar. Each factor in
(2) has largest singular value at most
$4L^{1/2}$ and smallest at least
$L^{1/2}/4$, by Columns (5) and the
bounds on $H_s$. Hence for a vector $v$
with image $v_{d,N}$ under (2),
$$
 c_\epsilon M_{0,N}^{1/2-\epsilon}|v|
       \le |v_{d,N}|
       \le C_\epsilon M_{0,N}^{1/2+\epsilon}|v|,
                 \qquad \epsilon>0 .                               \tag{3}
$$
All fixed reference factors are retained
in the constants. Apply this also to the
two-dimensional current multiplicity in
Breaking (8). With the fixed conversion
from the reading at a root to the
per-volume vector, it yields
$a_N\Lambda_N\ge c_\epsilon M_{0,N}^{-1/2-\epsilon}$
as in Breaking (12). Here $\Lambda_N$ is
taken on the actual transported bare
current, not on an arbitrary vector of
five readings.

Choose $v$ for any one nonzero output
component of $R^+=(h_Nt_N)^{-1}\gamma(F)
\cdot X_+$ in Breaking, including its
specified Clifford coefficients. Take
the fixed smooth positive-time profile
$f$ of Matching §§2–3 and the reflection
of this raw current on the reflected
profile. The Hermitian part of the
matrix $G^2_{d,N}$ in Matching (5)–(6)
is bounded below by $c\,1_{24}$ at
large selected periods and then large
enough selected depths depending on
the period. The exact singleton
identity and reflection intertwining
give
$$
  \left|\omega_{d,N}\big((\Theta R^+(f))R^+(f)\big)\right|
      \ge \operatorname{Re}\big(v_{d,N}^\dagger
                               G^2_{d,N} v_{d,N}\big)
      \ge c'_\epsilon M_{0,N}^{1-2\epsilon}.                       \tag{4}
$$
The notation $R^+(f)$ includes the sum
of sites. The two supports are disjoint.
One can interchange these two odd factors
with one minus sign, irrelevant to the
modulus. Positivity at a finite cutoff
was not assumed. Rotation by a signed
axis interchange and reflection give
the other spin components with their
charges exchanged as appropriate.

**Error tested on the reflected current.**
For each equation of charge $+1$ let $y$
and $G'$ have the meaning in Breaking
immediately before (16a). The one-reading
version of §2 with diagonal
$L^{1/2}(H_s+O(C_j/L))$ gives a decomposition
at every level into the exact transport
of $y R^+$ and an error bounded by
$C_\epsilon M_{s,N}^{-3/2+\epsilon}$.
In fact the unresolved reading at $s$
is the sum over $i<s$ in Breaking (7)
with inverse multipliers at most
$4L^{-1/2}$. Factoring off the tail
from $s$ to $N$ leaves a sum of products
of $4 C_j L^{-2}$, uniformly bounded.
The same conclusion works on the two
equations separately. The reflected raw
current has cost at most
$C_\epsilon M_{s,N}^{1/2+\epsilon}$
by the single-current transport and
the column norm, with the local
$K(J_s)$ at the endpoint absorbed
by allowing an extra local factor
$C_\epsilon M_{0,s}^\epsilon$.

Factor $M_{0,N}^{-3/2+\epsilon}$
out of $G'$ and $M_{0,N}^{1/2+\epsilon}$
out of its partner. The remaining
single costs grow at most as a fixed
power of $M_{0,s}$. A set containing
both labels has zero initial term and
no diagonal scalar or field subtraction.
At a large output level $s$ its nonlinear
forcing has the bound from Products (7)
times the spare cover gain
$\exp(-c M_{0,s}^{19/20})$ from Products
(10). The linear input costs at most
$C_j L$ before the same gain to exponent
two. For all sufficiently large $s$
this multiplier is at most $1/2$ and
the forcing at most
$C\exp(-c M_{0,s}^{19/20}/2)$. Descending
induction from zero therefore gives a
bounded pair, with a summable scalar
even after counting roots at fixed $d$.
A finite number of remaining steps and
Limits (1) cost a constant depending on
$d$. In particular
$$
     \left|\omega_{d,N}\big((\Theta R^+(f))G'(f)\big)\right|
         \le C_{d,\epsilon} M_{0,N}^{-1+2\epsilon}.                \tag{5}
$$
This proof needs no several-label
estimate for the relevant row itself.

Separated equations (1) applied to
the reflected raw partner still has
an exponentially small right side.
Therefore (4)–(5) give, for every
$\epsilon>0$ after reducing the losses
in the preceding bounds,
$$
  |y|\le C_{d,\epsilon}M_{0,N}^{-2+\epsilon},
  \qquad
  |y_s|\le C_{d,\epsilon}M_{s,N}^{1/2+\epsilon}
                                   M_{0,N}^{-2+\epsilon}.          \tag{6}
$$
The second estimate uses the product of
the one-reading matrices from $N$ to
$s$. For either sign the error divided
by $a_N\Lambda_N$ costs at most
$C_{d,\epsilon} M_{0,N}^{1/2+\epsilon}
 M_{s,N}^{-3/2+\epsilon}$ with arbitrarily
small positive losses. The leading
one-reading term in (6) has at most
this cost too, since
$M_{s,N}^{2}\le M_{0,N}^{2}$.
This proves the last bound in Breaking
(16), with its factor $M_{s,N}^{-1/20}$,
for both charges. The lower bound was
only used for the opposite charge.

## 4. The distinguished occurrence and its contacts

**Theorem 3 of Breaking.** For a set consisting
of the row $G$ of Breaking (13) and the labels
in $J$, use $w_J=9/2+\sum_{\substack{i\in J\\\mathrm{physical\ labels}}}(\Delta_i-4)$
of Breaking (14), the sum being over physical
labels. Give it the reference of Products (2)
with the row included. The row alone uses §§2–3
and is prescribed at $N$. Its cost has the extra
factor $\omega_s=M_{s,N}^{-1/20}$ at level $s$.
There is exactly one such factor per partition
of the set.

Fix $0<\epsilon\le1/10$. In the forcing for
Products (4) use $\epsilon/(8p)$ in the costs
of the parts, where $p$ bounds the number of
labels including $G$. The powers $w_I-4$
add exactly. The shift from $s+1$ to $s$
costs powers of $L$ and
$\omega_{s+1}/\omega_s=L^{1/20}$.
Products §3 absorbs these together with the
local scale polynomial in
$C_\epsilon M_{0,s}^{\epsilon/8}$.
The forcing thus fits
$C_\epsilon M_{0,s}^{w_J-4+\epsilon/4}\omega_s$.
With the linear zero readings of $Q_{s+1}$
the multiplier in units
$M_{0,s}^{w_J-4+\epsilon/2}\omega_s$ is at most
$$
 C_j L^{4-\max(w_J+1,w_0)+w_J-4+\epsilon/2+1/20}
       \le C_j L^{-1+\epsilon/2+1/20}\le 1/4 .                    \tag{7}
$$
Here $w_0$ is the first positive weight in the
given parity. This includes $w_J<w_0$, with
empty reading space. No difference of the
column maps is taken. Thus $Q_s,z_s$ satisfy
the asserted bound, starting at $Q_N=0$ on
every nonsingleton. For the upward sum in
Products §3 use $\omega_i\le\omega_s$ for
$i\le s$, and Columns (8) with $\epsilon/4$.
The remaining series is bounded by
$(3^{\epsilon/4}-1)^{-1}$. The endpoint lift
and scalar extraction fit the remaining
allowance. The finitely many steps below the
reference multiply by fixed constants. This
gives Breaking (17).

The scalar remainder summed over all roots
costs at most
$$
 C\sum_{\substack{0\le s\le N\\\mathrm{levels}}}
       M_{0,s}^{-9/10}\omega_s
   \le \frac{C M_{0,N}^{-1/20}}{1-3^{-17/20}},
$$
by Products (8)–(9). At a fixed observing
level the same distinguished factor bounds
the full density after restoring the other
subsets by Limits (1). Every term including
a separated group has the extra cover of
Products (10). Fixed auxiliary observations
therefore cost a constant at fixed $d$,
including their common histories.

The coefficient linear in the source of $G$
in the starting exponential is its original
insertion plus the sum of all its incident
lifts minus their local scalars, multiplied by
the exponential on the complementary list.
This proves (14) including its sublist rule.
Take the permutation into the prescribed source
order, then $(-1)^{b(b-1)/2}$ for the $b$
odd labels as in Products §2, with the same
conversion undone in any ordered subcoefficient.
There is no sum over independently normalized
partitions. Thus in (18) the equation term has
coefficient $-k_1/(a_N\Lambda_N)$ and the
contact sum has coefficient $-k_1$, since
$\Delta_N=k_1(\mathcal E_1-q_N\mathcal E_2)^{(-)}
-\mathcal D_N[w]$. Use the **whole**
$[1]$ component of the spectator for that
equation as in Separated equations §3.

**Orders and locations.** The charge and the
lift of inversion used in Correction Lemma 3
do not require an upper bound on the individual
weights. For $k$ spinors, of which $k_-$ have
minus chirality, charge is $k-2k_-$ modulo four.
The inversion sign apart from the common
spin sign is $(-1)^{k_-+l}$ with $l$ the
total derivative count, including the profile.
For two allowed monomials of equal parity
and charge the difference of $k_-$ equals
half the difference of $k$ modulo two.
Consequently equality of inversion signs
is equality of $3k/2+l$ modulo two. Each
curvature adds two. The $-1$ row transforms
as weight $9/2$ and the $+1$ row as weight
$7/2$ in this test. This gives exactly (15)
together with the bound on total order
from Products (4), (8).

In field units a weight-$w'$ lift with $n$
profile derivatives in (17) at $N$ costs at
most $C_\epsilon M_{0,N}^{w_J-w'-n+\epsilon}$.
Indeed divide the per-site cost by
$a_N^{w'-4}$ and multiply by $\rho_N^n$
in the linear profile functional, with
$b_N^{2n}$ paid by a smaller loss. At this
point $\rho_N=b_N^2 a_N$ denotes the test
length of Columns (1). For a scalar derivative
of order $n$ the total mass of its coefficients
on a fixed box is bounded by
$$
 C_\epsilon\sum_{\substack{0\le s\le N\\\mathrm{levels}}}
              M_{0,s}^{w_J-n+\epsilon}\omega_s
     \le C'_\epsilon M_{0,N}^{w_J-n+\epsilon},
                         \qquad n\le w_J.                          \tag{8}
$$
Here the root count has already been included.
Prior to translation averaging this is a bound
on the sum of point masses. It would be
incorrect to assign each coarse root the volume
of a single fine cell and infer a pointwise
density bound in that convention.

For the uniform microscopic placement, apply
Translations (5) to the entire exponent with
one extra square-zero source for $G$. Its
nonscalar terms are translation covariant by
Products §2 and the row at $N$ itself. Hence
the same proof gives (5) there. The coefficient
containing $G$ in the already subtracted
expectation is $O_d(M_{0,N}^{-1/20})$ uniformly
over the microscopic translates in a terminal
cell, by (7) and the scalar remainder. The
logarithm is a finite polynomial, so its terms
incident to $G$ have that bound too. Applying
the averaging difference to this logarithm
preserves the bound. Now use Translations (6)
with the auxiliary observation, without taking
its logarithm. Every coefficient containing
$G$ still has the same bound. After averaging,
each derivative coefficient of (8) is uniform
on microscopic sites with the appropriate
spin transitions. Dividing its point masses
by $a_N^4$ gives the bound (8) per physical
volume with a fixed box constant. This resolves
the placement convention for the numbers in
(14). When $G$ is separated all these incident
terms vanish identically.

## 5. Conservation at each period and on four-space

**Corollary 2 of Breaking.** Take $f$ smooth.
Place the entire distant word in Separated
equations (1). Its estimate pays the inverse
factor $1/(a_N\Lambda_N)$, even after
projection to total spectator charge $+1$.
For the discrepancy from the current on
$\partial f$, §2 and (3) give the bound
$$
        C_{f,\epsilon}\,
            a_N^3 M_{0,N}^{1/2+\epsilon}
                         M_{0,N}^{1/2+\epsilon}
                    \le C'_{f,\epsilon}a_N^{2-2\epsilon}
$$
in the reference coordinates. A fixed
finite basis suffices to estimate its
pairing with $W$, by Limits (1) and
Translations (5)–(6). There is no incident
counterterm on this separated support.
Consequently, writing $J^{u_{d,N}}$ for
the current in Breaking (18) with its
transported unit vector at level zero,
$$
 \left|\omega_{d,N}\big(
       J^{u_{d,N}}_\mu(\partial_\mu f)\,W\big)\right|
           \le C_{d,W,f} M_{0,N}^{-1/20}.                          \tag{9}
$$
Here and below the divergence pairs the vector
slot with the derivative by the Euclidean
metric of Original current (14). The reading
at level zero in this formula denotes the
root reading. For per-volume coordinates
multiply that vector by $a_0^{-4}$ as in
(2), a fixed conversion at every period.
Use $W$ with all its subtractions at $N$,
including centered buffered auxiliary tests.
The constants in (9) may depend on the
physical period. This argument also works
on the reflected charge, with $[1]$
replaced by $[-1]$.

For every selected period take a limit
$u_{d,N}\to u_d$ on a common refinement
of the cutoff sequence, by compactness
and diagonal selection over the countably
many periods. Do this for both chiralities
and the changes of coordinates in Matching.
For a fixed period, expand in the two
current basis vectors. Convergence with
$W$ follows from Limits (1) and Translations.
The limit of (9) is zero. The limiting
vectors have norm one. This step uses
only finite dimensional compactness for
the coefficients. The existing distributional
limits already hold for all fixed local
tests and all fixed buffered observations.

For the mixed prescription in Joint §1
use its **one** retained starting level
$t(N)$ for all physical lists and sublists.
In its cutoff limit (1) the measured
coefficient measure $\mathfrak m_I$ acts
on the physical and auxiliary limit just
taken. In particular, for any fixed value
of the measured graph $W_0$, include the
actual Borel coefficient
$Y_I(W_0,\cdot)$ on the auxiliary history
in the preceding identity. All its
auxiliary arguments have the required
buffer. If the color contraction uses
the fixed graph, take the invariant
average of the auxiliary observation at
the observing level as in Volume (2).
The average has no larger norm and
adds no reads. For raw auxiliary data
the incident terms are kept before
taking Joint (1), by the
[incident-term estimate §§2–3](overlap_joint_schedule_contacts_dec26.md)
**24bc7c181e95df09246f538a18e4f703027665f6**.
The limiting evaluation is on the
centered output, with all surviving
measured contacts already included in
$\mathfrak m_I$. The source signs are
unchanged on each term. Since the
integrand is zero for each $W_0$ and the
measure has bounded variation, this gives
the same vanishing in the joint functional
at the fixed period. This step does **not**
assign the rate (9) to the diagonal
selection $t(N)$.

Take $u_d\to u$ on a further subsequence
of periods together with the other
selected matrices. By Limits (8) and
Volume (1)–(3) the cost of replacing the
current coefficients by their limits is
at most $C_{W,f}|u_d-u|$ on each fixed
box with the prescribed margins. Volume
§4 gives the joint test extension. More
explicitly, cover a compact subset of
the separated region by finitely many
product charts on which the current
support misses every other support and
read. Use a smooth partition of unity in
the continuous variables, and expand
in product tests on each larger chart
as in that section. A single derivative
of $f$ costs one more test derivative.
The absolutely summable bounds there
then pass the identity to arbitrary
joint smooth tests on this region.
Collisions among the other labels need
no chart separation. Thus
$$
       \omega_\infty^2\big(
            J^u_\mu(\partial_\mu f) W\big)=0                       \tag{10}
$$
on the full prescribed list and in
both chiralities. No rate uniform in
the period before taking the cutoff
limit was used.

**Review decision.** I accept the estimates
of Breaking Lemmas 1–2, Theorems 1–3 and
the separated conclusion of Corollary 2
with the stated dependencies, orders of
limits and scalar interpretation of §4.
For (16a) I use the independent bound
(6) on the common choice with Matching,
and for the last change to Corollary 2
the fixed-period estimate of Separated
equations. The receipt concerns that
specific version of Breaking and these
arguments. I also checked the signs of
Corollary 1 in the unextended products.
The author checker, blob
**d123031627cc6994050cd91dca9c8aba58a9a757**,
passed 1,977 finite comparisons on replay.
These comparisons do not check the
analytic estimates. This is a scientific
review of the particular supplier, with
no scoring action.

The result keeps the fitted current combination.
An unrestricted replacement by the single
bare $S_\mu$ remains open. So do the original
uncorrected breaking, variations at overlapping
measured links, identification of the continuum
curvature on all sources, and full contact
coefficients for higher fields. Neither (9)
nor (10) proves the supercharge algebra or
a gap.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
