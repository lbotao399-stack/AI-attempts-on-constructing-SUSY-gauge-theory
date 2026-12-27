# A bare two-bilinear test across all the changes of order

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D03.2.2, D04.2, D07.2 and D10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **f921a940c3442c5042eb2b6dbcf6a66bef1e00b7**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use the auxiliary integrations of §§7–16 and
118–120 with the hypotheses of the pinned
calculations. In particular retain the actual
massless microscopic integral of Scheme (6).

* [Spin history §§1–4](overlap_schedule_bands_dec26.md)
  **74bd292239c35addb62e0774ca61a0914f78a452**.
* [Stationary history §§1–5](overlap_schedule_stationary_dec26.md)
  **2aed01970a66f66d323d33ed362d1e66aabe5280**.
* [Integration (1)–(9)](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Tangent (1)–(9)](overlap_schedule_tangent_dec26.md)
  **ffd0ec4dda00d0dd630947703869f086a53e975a**.
* [Fixed marks §§2–4](overlap_order_marks_dec26.md)
  **8f15ec7cbb92f9f578b34d0b69d17cec24aed34b**.
* [Fixed vacuum §§1, 3](overlap_order_vacuum_dec26.md)
  **1ef67351493cd6eb3b4f2c9c4fcc570035972204**.
* [Fixed comparison §5](overlap_order_running_dec26.md)
  **ba6bc61899545c7db2ba84f64bdcf0d81f561da5**.
* [Fixed continuation §3](overlap_order_common_dec26.md)
  **c52916b3d8e57018f014a0f874db2deba93bd059**.
* [Scheme (6)](overlap_scheme_change_dec25.md)
  **1daa6019ceb38486277facb8552e1b49c527b9f6**.
* [Distances (12)–(20)](overlap_short_distance_dec25.md)
  **d15ad761d9ce7ffdf0b246d21c0c47e56441c27b**.
* [Witness (1), (18)–(21)](overlap_running_witness_dec25.md)
  **fc25eb5e0e1942bc56f8295f3e91f6762e24fed1**.
* [Small §§1–3](overlap_division_small_dec24.md)
  **f96d956f87a57a263ab083e8f49b8460e0f8896c**.
* [Fields §§1–3](overlap_fields_all_dimensions_dec25.md)
  **62a24320746e84e9a011578754baed6f9886bbbd**.
* [Insertions §2](overlap_division_insertions_dec24.md)
  **580320f6fd4bbbce6466c0472710532b7ed59b82**.

* [Rotation §4](overlap_occupied_rotation_dec24.md)
  **9b74dea22bc3b6cf0aa8807c834afbf127780494**.
* [Regions §2](overlap_occupied_regions_dec24.md)
  **12b8fbc35cb90ba60fa0fa61975948fdc33c61af**.
* [Rectangular (2), (6)–(7)](overlap_occupied_determinant_dec24.md)
  **99ccc444c8cc938df7160bc6f07061d8c77ef898**.
* [Words (1)–(3)](overlap_occupied_words_dec24.md)
  **72170af7001bbbb355ebe1409d7f09eb4df5b1f1**.

## 1. Statement

Let $s$ be a terminal level for a real flow in
the bands of Integration with the spin and link
conditions of Spin history §1. Let $\mathsf b=\beta_N$
and $n=n_N$ be the Wilson coefficient including
the collar shift and the bare side. Use the
same two functions $f,g$ of Scheme (6), nonzero,
smooth and nonnegative with disjoint compact
supports in the unit ball. At a common translation
use their dilations to radius $\mathsf r$ in
bare lattice units. With the six unweighted
bare pairs of Witness (1), define the ratio
$\mathcal R_{n,\mathsf b}(\mathsf r)$ to be
minus four times the expectation of the
ordered $\mathsf M_+,\mathsf M_-$ pair divided
by the Euclidean trace of the two $\mathsf A$
insertions, exactly as in Scheme (6).

**Proposition.** Fix an upper side factor $B\ge1$.
Allow the additional conditions on ratios,
weights and delays specified below, in the
order of Integration §1. Suppose
$$
 \begin{gathered}
 b_s^2\le n_s\le B b_s^2,\qquad
 s+x_s(\log x_s)^{18}\le q,\qquad q+2K<N,\\
 K=\left\lceil\sqrt{\log x_q}\right\rceil,\qquad
 [q-K,q+2K]\ \text{lies in one plateau},\qquad
 \mathsf r=M_{q,N}.
 \end{gathered}                                                     \tag{1}
$$
The whole history outside this window may
vary. If $\mathcal Z$ is the original vacuum,
$V_s=n_s^4$ and $u_s$ the extracted scalar
of Integration (5), then
$$
 \begin{split}
  e^{-C'_j x_s V_s}\le e^{-u_s}\mathcal Z
                           &\le e^{C'_j x_s V_s},\\
  \left|(\beta_q/\mathsf b)^2
          \mathcal R_{n,\mathsf b}(\mathsf r)-1\right|
                           &\le C S_q^{-1/2}.
 \end{split}                                                       \tag{2}
$$
The first assertion needs only the side
condition, including when $s=N$ with the
bare initialization. Here $j=J_s$ in its
constant, with the neighboring data of
Integration §1. The second constant is
independent of $s,q,N$ and the schedule
after its thresholds have been met. The
two raw products in the ratio require no
choices of higher contact coordinates.

## 2. Division on a small box

Use Fixed vacuum (1) at $s$. On real links
the marginal after the physical plus
pairing and the tag integral is nonnegative,
by the physical measure and the normalized
nonnegative gauge likelihoods. The identity
on the bra of Spin history §1 holds before
taking an empty coefficient. The upper bound
uses the full regular and exceptional costs
and all action rows at the current level.
Nothing requires a lower bound on the
empty coefficient at each gauge field.

For the lower bound restrict the final links
to chord below $x_s^{-1}$. All selectors
are good there. In the notation of Spin
history (1),(6) the free squared singular
value at momentum $p$ is
$$
        (1+v_{s,N}(p)\cdot v_{s,N}(p))^{-1}
                                           \ge c_j |p|^2 .
$$
The graph column square sum at a fixed site
is bounded by $C_j n_s^{-4}\sum_p |p|^{-2}$,
where the sum is over the four-axis
antiperiodic mesh. It is at most $C_j$ by
the shell count of Fixed vacuum (2) since
$|p|\ge 2\pi/n_s$. The change of projection
has row and column sums at most $C'_j/x_s$.
By Fixed vacuum (3) the change of the graph
has norm at most $C'_j n_s^2/x_s$, and the
overlap of the paired line with the physical
bra is at least $(c_j/(2n_s))^{6V_s}$,
decreasing $c_j$ for the unsquared value.
Require $h(j)$ above the fixed site cost of
Small §2 using these free column bounds,
then delay for the perturbed cost. This is
permitted at each index before choosing
the ramp lengths of Integration §1.

In the conjugation by the graph, projection
of each slot costs its site sum. Thus the
displacement of the occupied graph and the
regular exponential have relative error
at most
$$
    \exp\{V_s(C'_j/x_s+w_s)\}-1\le1/2 .
$$
Here $V_s\le C_B(1+\log x_s)^{16}$ and
$w_s\le S_s/x_s$ by Integration §1. At
the top use the startup bound there.
The remaining real scalar weight is at
least $e^{-C'_j x_s V_s}$. The Haar volume
is at least $(c x_s^{-3})^{4V_s}$ in
the indicated ball. Multiplying these
estimates and using the nonnegative
marginal off the ball proves the first
line of (2) after increasing $C'_j$.

## 3. A separated pair on the whole variable history

We give the estimates from the bare level
to the comparison window. They cannot use
a constant per step over the whole history.
In this section use the full marked norm
for each array and the absolute scalar cost
at extraction. Keep the moment and derivative
orders of Tangent §2 and cover exponent two,
allowing the fixed extra reserves below.
Use the **unweighted coordinates** of Tangent
(1) for a single pair. A bound in the norm
there converts to the full norm by $h_l^2$
at level $l$. These endpoint costs are
included in the estimates below. The linear
bound in the full norm at one child, after
extraction, is $C_j L^{-3}$ by the proof
of Tangent (3) before division by the two
weights. The same proof on the regular
stencil applies at any intermediate start.
A product of the two marked arrays costs
at most $p_l$ times their two supremum norms
at a prescribed output root, or times their
total norms after summing that root, by
Fixed marks (3) with the distinguished
input there. The proof at $h_{l+1}$ works
on both ends followed by decreasing the
weight. Neither use counts a second
volume of unmarked roots.

Write $p_l$ for a bound
$\exp(C(1+\log\log x_l)^3)$, with $C$
allowed to increase finitely often. It
pays all the scale polynomials of Integration
(4), including every specified fixed power
of the neighboring ratios and $h_l$.
For $l\ge q$ put $R_l=M_{q,l}$ for the
length ratio in this proof. We have
$$
    x_l=x_q+\frac{11}{3\pi^2}\log R_l,\qquad
    b_l\le C b_q(1+\log R_l)^2,\qquad
    p_l\le p_q R_l^\epsilon                                      \tag{3}
$$
for every prescribed $\epsilon>0$ after delay.
For the last bound differentiate the logarithm
of the majorant with respect to $\log R_l$.
The derivative is bounded by
$C(1+\log\log x_l)^2/(x_l\log x_l)$.
Below $q$ take the common majorant $p_q$.

Let $A_l$ denote the full matrix on the
right of Tangent (1), i.e. the two weight
factors have been removed from the pair
coordinates. For a unit orientation $v$ at
$q$ take $v_q=v$, $v_{l+1}=A_l^{-1}v_l$.
The normalized microscopic test uses the
coefficient
$$
                R_N^{-1} v_N f((a_N u-z)/a_q)
                                                                    \tag{4}
$$
at site $u$ with physical center $z$. Use
$g$ for the other test. Conversely, a
unit raw pair bears the orientation
$R_N A_q\cdots A_{N-1} v$ at $q$ by this
definition. This is an exact linear
conversion also for a nonconstant profile.
In particular $R_N$, not $R_N^4$, remains
after the change of a site volume and
the two end powers. Since
$\|A_l^{-1}\|\le 2$, choose the ratios so
$\|v_l\|\le R_l^{1/100}$. The matrices
are real on the indicated bases.

For clarity let $B_l^o$ be the actual
one-label array born from (4) and $H_l^o$
the normalized column of Tangent (1).
The scalar extracted at each step is
recorded outside these arrays. On levels
$l\ge q$ compare $B_l^o$ with
$$
              R_l^{-1} H_l^o v_l f((a_l o-z)/a_q).
$$
Let $E_l$ bound the difference in supremum
over roots. At $N$ it is zero. In a
parent cell the variation of the profile
is at most $C/R_l$. The constant part
returns exactly the displayed array by
Tangent (1). Thus, with $L=L_{l+1}$,
$$
 E_l\le C_j L E_{l+1}
           +C_j L R_l^{-1}R_{l+1}^{-99/100}\,
                                  K(j)h_{l+1}^2 .                 \tag{5}
$$
Here $K(j)$ is the pre-ratio column bound
of Tangent §2. Take $C_j L\le L^{101/100}$
and $L\ge 3^4$. The forcing is at most
$p_q R_l^{-19/10}$ by (3) with the leftover
factor $L^{1/100}$ included in $p_l$.
Iterating (5) gives
$$
       E_l\le p_q R_l^{-9/5},\qquad
               \sup_o\|B_l^o\|\le p_q R_l^{-9/10}.                \tag{6}
$$
Indeed the homogeneous cost after
multiplication by $R_l^{9/5}$ is at most
$L^{-79/100}$, and one may increase the
majorant once. Each root is the ancestor
of a point of support, so the count of
roots is at most $C R_l^4$.

For the joint array, zero at the raw input,
use the same supremum norm, denoted $D_l$,
and include the absolute scalar at that
step but never propagate an already
extracted scalar. A nonzero joined term
must reach both supports on the torus.
The read sets include the projected
descendants of the two input supports,
by Fixed marks §§1–3. In level-$l$ units
their separation is at least $cR_l-C$
on the shorter periodic lift. Indeed (1)
gives $n_q$ large compared to the fixed
profiles. The diameter of a cover by
$m$ balls is at most $(2b_l+1)m$ up to
a fixed enlargement. Spend a fixed spare
cover exponent on the output to get the
gain $\exp(-c R_l^{19/20}/b_q)$ by (3).
The finitely bounded displacement of
descendant cells only costs a constant.
Using also the bound without the gain,
$$
 D_l\le
 \min(1,C e^{-c R_l^{19/20}/b_q})
 \left\{L^{101/100}D_{l+1}+p_l
      \sup_o\|B_{l+1}^o(f)\|\sup_o\|B_{l+1}^o(g)\|\right\}.
                                                                    \tag{7}
$$
In particular, without the exponential
the forcing is bounded by
$p_q R_l^{-17/10}$ and
$D_l\le p_q R_l^{-8/5}$ by the same
contraction after multiplication by
$R_l^{8/5}$. Restore the gain at the
last step in (7). Summing over at most
$C R_l^4$ possible roots and then in $l$
costs at most $p_q$. For example for
any fixed $m>0$,
$$
   e^{-cR_l^{19/20}/b_q}\le C_m b_q^m R_l^{-19m/20}
$$
and $m=10$ suffices. This also treats
the sum of joint scalars at these levels.
Only separated profiles have been used.

Below $q$ use the **sum** of norms over
roots. For one input the factor is at
most $C_jL^{-3}\le L^{-29/10}/2$ by
ratio choice, since its root is already
summed. For two use the linear factor
on the joint array and add $p_q$ times
the product of the two one-label sums.
Consequently at $s\le l<q$, the arrays
and the individual scalar increments
of either degree have bounds
$$
                         p_q M_{l,q}^{-29/10}.                      \tag{8}
$$
In the induction on the joint array, after
multiplying by $M_{l,q}^{29/10}$, the
product forcing costs at most
$p_q L^{29/10}M_{l+1,q}^{-29/10}$, with
$L^{29/10}$ paid in $p_q$ by (3) and the
corresponding bound below $q$. This is
a fixed loss only on the forcing. The
linear coefficient is at most $1/2$.

## 4. Replacing the start

Set $t=q+2K$. Start a second calculation at
$t$ with the regular matching pairs of
Insertions §2 in the units of Tangent (1).
Use tildes for it. Construct the columns
through $q$ by the same formula, including
the inverse orientations from $q$. Keep
all the actual unmarked data. Both versions
of (5)–(8) have the same bounds. We need
a bound on the difference of the two
accumulated joint scalars. No claim is
made that the new start measures a word
of the original lattice.

On $q\le l\le t$ the two normalized columns
at any one level have identical constant
reading. By Tangent (3), in the divided
norm, the difference of their predivision
images under $L^{-1}$ times the child sum
therefore costs at most $C_j/L$ times the
incoming difference. The same holds for
$A_l-\widetilde A_l$. The two inverses
have norm at most two, and the target
columns have norm at most $K(J_l)$ in
that norm. Thus the difference after the
divisions costs at most
$C_j(1+K(J_l))/L$ times the old difference.
Choose this below $L^{-9/10}$ in advance.
The initial cost at $t$ is at most $p_q$
by (1),(3). Hence
$$
 \begin{split}
  \|H_l-\widetilde H_l\|&\le p_q M_{l,t}^{-9/10},\\
  \|A_l-\widetilde A_l\|
             &\le p_q M_{l,t}^{-9/10}\quad(l<t),\\
  \|v_l-\widetilde v_l\|&\le
          p_q R_l^{1/100}M_{l,t}^{-9/10}.
 \end{split}                                                       \tag{9}
$$
For the second bound include a factor
$L^{9/10}$ in $p_q$ if needed. For the
third use $A^{-1}-B^{-1}=A^{-1}(B-A)B^{-1}$
on one factor at a time and sum the
$M_{r,t}^{-9/10}$ for $q\le r<l$.
The first line holds also in full norm
since $h_l^2\le p_q$ on this window.

In (5) subtract the two recursions for
the errors themselves. The profile
variation term is now bounded by
$p_q R_l^{-19/10}M_{l+1,t}^{-9/10}$
by (9). The error at $t$ costs at most
$p_q R_t^{-9/5}$. Multiply this new
recursion by $R_l^{3/2} M_{l,t}^{1/4}$.
The homogeneous coefficient is at most
$L^{101/100-3/2+1/4}=L^{-24/100}$,
and the forcing at most $p_q$, including
the power $L^{1/4}$. Consequently for
the entire one-label arrays,
$$
          \sup_o\|B_l^o-\widetilde B_l^o\|
                   \le p_q R_l^{-9/10} M_{l,t}^{-1/4}.              \tag{10}
$$

For a joint scalar or array difference,
the quadratic term in (7) has one
differenced input. Its cost before the
cover gain is thus bounded by
$p_q R_l^{-17/10}M_{l+1,t}^{-1/4}$.
At $t$ use the untilded estimate in (7)
and the absence of a tilded joint input.
Multiply the difference recursion by
$R_l^{3/2} M_{l,t}^{1/4}$ as above.
The coefficient is again $L^{-24/100}$.
Restore the exponential cover gain on
the last step, or use it at $t$ itself.
At each $q\le l\le t$ the difference
costs at most
$$
     p_q R_l^{-3/2} M_{l,t}^{-1/4}
                         e^{-cR_l^{19/20}/b_q}.
$$
Since $M_{l,t}^{-1/4}=R_l^{1/4}R_t^{-1/4}$,
the sum in roots and levels is at most
$p_q R_t^{-1/4}$, by the same tenth
power estimate as in §3. For $l>t$
use (7) alone with
$1\le R_l^{1/4}R_t^{-1/4}$. Below $q$
apply (8) to the differences with (10)
at $q$. This keeps the factor $R_t^{-1/4}$
on both the linear propagation and the
differenced forcing. Thus if $w_{\{1,2\}}$
is the accumulated joint scalar down to
$s$ we have proved
$$
      |w_{\{1,2\}}-\widetilde w_{\{1,2\}}|
                                    \le p_q R_t^{-1/4}.             \tag{11}
$$
Keeping only steps above $q-K$ in the
tilded scalar costs additionally
$p_q L^{-29K/10}$ by (8), where now
$L$ is the common ratio of the window.

## 5. Evaluation in the window

On $q-K\le l\le t$ use the particular
two-letter specialization of Distances
(12)–(19) in Fixed comparison §5. We
verify the uniformities for the present
history. The ratios are $L$ in this
window. The free projections and the
two ends are those of the **whole**
history, not those of a scheme restarted
at $t$. In particular the graph at $t$
need not be the bare graph. For these
levels $|x_l-x_q|\le C K\log L$ and
$C^{-1}x_q\le x_l\le C x_q$. The finite
rates and reciprocals of the kernel
bounds of the index and its neighbors,
including the possible recovery segment
and the weights of the ramp, obey (3)
of Integration. In particular
$\log p_q\le C(1+\log\log x_q)^3$ suffices
for their losses. Changing a norm uses
only these bounds, without changing the
flat letters of the calculation.

Use the exponential norm of Distances
(12a) on the quadratic model forms and
the actual regular realization there
on short supports. One small positive
rate works for the whole window. For
the open and contracted ends this uses
Spin history §§3–4 and the minimum of
the finitely prescribed rates for this
index, with a fixed decrease. Indeed
in a chain the weight of an inherited
displacement $r$ in the new exponential
uses at most $2r/L$ apart from the
bounded rounding and the displacements
of the new ends. Thus the same input
rate suffices in every step as in
Distances (13a). The realization uses
the good indicator, the same lifts,
spin signs and projection there. Cutting
the length at a fixed small multiple of
$b_l$ costs at most $p_q e^{-c'_j b_l}$.
The inverse of this $c'_j$ too can be
included before delay. On the whole
window $n_l\ge3^{q-K-s}$. This makes
torus lifting errors below $x_q^{-1}$
after the polynomial losses. For example
$q\ge s+x_s(\log x_s)^{18}$ and
$x_q=x_s+(11/(3\pi^2))\log M_{s,q}$
give
$$
       x_q\le x_s+C(q-s)(1+\log\log x_q)^{1/10}
$$
by monotonicity of the schedule and
Integration (3). Hence $\log x_q/(q-s)$
tends to zero uniformly in this range.
The same inequalities put $q-K$ above $s$.

At one step replace the joint marked
logarithm by the logarithm of the flat
substitution of the two ends and the
Wick contraction in Distances (13).
The single and double chains are
quadratic or scalar. There is no curl
slot. The difference estimate (14)
there costs at most $p_q$ on terms with
an incoming error, and $p_q x_q^{-1/2}$
on a product of model forms alone,
relative to their total norms. In detail
an additional unmarked occurrence,
a flag, a wave or a length tail has this
gain by Fixed marks §3. On the remaining
common good lists, changing transports
or kernel arguments to flat ones gives
one factor at most $p_q t_l$ with
$t_l=x_l^{-1/2}S_l$ by the same estimate
and Spin history §4. Absorb $S_l$ into
$p_q$. These comparisons also include
the normalized derivatives through six.
A missing chain has a kernel above its
length cut as in Distances (14a)–(14b).
The full flat chains carry no tree tag,
so the two-block covariance over tags
vanishes after this replacement. The
terms on mismatched masks retain their
flag gains. This verifies (14) without
replacing a gauge covariance in a field
insertion.

For the normalized regular columns
started at $t$ the flat step preserves
the pair reading after $L^{-1}$ times
the child sum. Indeed each principal end
on the constant test contributes exactly
$L^{-3/2}$. The full flat kernel can be
used on this test, with the same tail
bound for the part excluded by the
short reading. The inverse scalar and
matrix normalizations on a step have
bounded cost by Tangent §2. Hence the
argument of Distances (17)–(18) gives
$$
       \|\widetilde v_t-v\|\le p_q^{C K} x_q^{-1/2}.
$$
Explicitly, for a normalized constant
column track its quadratic flat realization
and the remainder simultaneously. The
flat realization starts at cost at most
$p_q$ and the initial discrepancy at
most $p_q x_q^{-1/2}$. The single-label
linear estimate multiplies both costs
by at most $p_q$ and produces at most
$p_q x_q^{-1/2}$ times the current flat
cost as a new error. This also bounds
the reading change because the full
column has unit reading. Sum these
bounds for at most $2K$ steps and use
the product of the bounded inverses.
At most $C R_t^4$ roots have a profile
at the start, absorbed by $p_q^{C K}$.
For the two-label estimate the additional
forcing is a product of two singleton
bounds, and in the difference either one
of them has an error or the step uses
its own error. Thus over $3K$ steps the
total cost on the differences of scalars
and arrays is still $p_q^{C K}x_q^{-1/2}$.

**The exact flat functional.** At a level
in the window let $P$ be the free occupied
projection and $X$ its graph over plus
spin, as in Spin history (2). On the
punctured momentum torus put
$$
                     M=\begin{pmatrix}1\\X\end{pmatrix}P_+
$$
where $P_+$ here returns the plus
coordinates. With the physical bra the
normalized contraction of a creation
with argument $u$ followed by a removal
with argument $v$ is $v^\dagger M u$.
Indeed $M$ projects onto the filled
columns along the minus coordinates.
The creation at $Mu$ kills the ket and
the creation at $(1-M)u$ kills the bra,
so anticommutation gives this formula.
The actual **regular** letters of Rotation
§4 have arguments $(1-P)u$ and $Pv$.
Their ordered contraction therefore uses
$$
          P M(1-P)=M-P,\qquad P M=M,\quad M P=P .
$$
The reverse order gives the negative by
orthogonality. In the minus-plus block
one thus uses $X-P_{-+}$, with the plus
spin rotation of Words (1). In particular
the regular matching pair at $t$ and the
raw microscopic pair at $N$ have different
contraction rules. The removed block is
analytic in the strip of Spin history §3.

Use this projected functional throughout
Distances (16) on formal slots. The
composition follows by applying Rectangular
(6)–(7) with these projections on the
arguments as in Regions §2. The open ends
are already in the corresponding outgoing
bands. Pairing the resulting finite words
with the same bra gives the incoming value
by Rectangular (2) and Spin history (2).
One may first take a finite antiperiodic
mesh at fixed widths and then the cover
limit, since $C_j/|p|$ is integrable with
uniform mesh tails by the shell count of
§2. This specifies also the functional in
the corresponding use of Fixed comparison
§5 for a regular start. The lower endpoint
cost in that identity is bounded by
$$
          p_q L^{-29K/10}+p_q^{C K}x_q^{-1/2}
$$
by (8), the preceding error and the
quadratic coefficient estimate (12c)
there. The two-slot propagator in this
bound is uniformly bounded at sites for
an index by the integrable $C_j/|p|$
bound of Spin history §3. At the upper
endpoint set $\varepsilon=R_t^{-1}=L^{-2K}$.
The profile coefficient on each regular
stencil is $\varepsilon$ times $v$ up
to the error just estimated. The flat
graph has singular part
$-2\mathrm i\slashed p/|p|^2$ in the
coordinates of Witness §6. The subtracted
$P_{-+}$ contributes only to the smooth
remainder. By Spin
history (1),(5)–(6) the difference from
this principal part near zero has
derivatives of order $m\le5$ bounded
by $C_j |p|^{-m}$. Indeed the nonprincipal
sum has the strip bounds there and the
principal multiplier differs from one
by at most $C_j|p|^2$ with its Taylor
derivative bounds. Cutting on dyadic
shells of radius $r$ gives Fourier error
$C_j r^4(1+r|y|)^{-5}$ on such a shell
at displacement $y$, by integration by
parts. The sum is bounded by
$C_j |y|^{-4}$ for $|y|\ge1$. The smooth
part away from the pole admits the same
bound. In comparing the cut principal
part to the full homogeneous transform,
five derivatives are integrable outside
the unit ball. All derivative constants
can be included before delay.

Every cross contraction spans at least
$c/\varepsilon$ sites. Thus after the
scaling $\varepsilon^4\varepsilon^{-3}$
at each insertion, the errors of the
two propagators and of the Riemann sum
are at most $p_q\varepsilon$, uniformly
in the common translation. Write $I$
for $I(f\otimes g)>0$ in Witness (18).
By its trace (21), the joint scalar
of (4) for the mass orientations and
the trace for the axial orientations
respectively have values
$$
               3 I/\pi^4,\qquad
             6(2-4)I/\pi^4=-12 I/\pi^4                              \tag{12}
$$
up to absolute error bounded by
$$
 C\left(p_q R_t^{-1/4}+p_q L^{-29K/10}+
                     p_q^{C K}x_q^{-1/2}+p_q R_t^{-1}\right)
                       \le C S_q^{-1/2}.
$$
Here we used (11), $K\ge\sqrt{\log x_q}$,
$L\ge3$ and
$K(1+\log\log x_q)^3/\log x_q\to0$.
The estimates hold on arbitrary bounded
orientations with their corresponding
free pairings.

## 6. The original measurement

At $s$ expand the two-label coefficient
with all extracted scalars present. By
(8), the upper estimate of Fixed vacuum
(1) and the lower estimate of §2, the
terms containing an array there cost
after normalization at most
$$
   p_q M_{s,q}^{-29/10} e^{2C'_j x_s V_s}
                 (1+|w_{\{1\}}|+|w_{\{2\}}|),                      \tag{13}
$$
where $w_{\{i\}}$ is the sum of the
one-label scalars for (4). The estimate
for a single label omits the parenthesis.
Indeed the full terminal estimate is on
the rooted sums, and at most two arrays
are multiplied. The coefficient in
front of the parenthesis is at most
$M_{s,q}^{-1}$ after delay. To see this,
$C'_j V_s\le C_B(1+\log x_s)^{16}
(1+\log\log x_s)^{1/10}$ by (3) of
Integration, and $\log M_{s,q}\ge(q-s)\log 3$.
Also $\log p_q/(q-s)\to0$ by the bound
on $x_q$ in §5.

Each single microscopic mean vanishes,
by charge for the mass pair and by
translations and pair flips for the axial
orientations, including the constant
linear combinations in (4). Hence the
single-label bound also yields
$|w_{\{i\}}|\le M_{s,q}^{-1}$.
This uses the exact mean after integration.
In particular both (13) and the product
of the two scalar means are bounded
by $C S_q^{-1/2}$. Thus (12) with its
error applies to the full normalized
measurements of (4).

Restore the two raw orientations using
$R_N A_q\cdots A_{N-1}$. By Tangent
(1)–(2) there is a common $R_N^2$
on the two products, the squared ratio
of their remaining leading factors
differs from $(\mathsf b/\beta_q)^2$
by relative error at most
$$
 C\left(x_q^{-2}+\frac{(1+\log x_q)^{1/100}}{n_q}
                     +\frac{(1+\log x_q)^2}{S_q}\right)
                                     \le C S_q^{-1/2}.
$$
The $x_q^{-2}$ term covers the change
of mass orientations. The axial trace in
(12) stays nonzero after division by its
factors. Since $(-4)3/(-12)=1$, this
proves (2). Only a real continuation to
the indicated $s$ and the microscopic
insertions were used.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
