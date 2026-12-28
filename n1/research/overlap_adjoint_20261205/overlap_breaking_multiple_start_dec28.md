# Products of microscopic equation and breaking rows at the first step

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2, E08.2 and E10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input main **099b60a8552f05b6741ddae4538ebc90348ce12e**, with the
[one-row estimate](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/5037e2d94b340c8c76e82d4bbb906e989829982a)
at **5037e2d94b340c8c76e82d4bbb906e989829982a**.

Keep the selected massless adjoint Majorana half-overlap,
periodic SU(2) gauge links, four antiperiodic spin axes,
trivial imposed center, zero angle, the smooth collar,
the positive exponent, orientation and single original
denominator. Retain the hypotheses of the cited adjoint
estimates and their [November input](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use the increasing schedule with its almost-every-coupling
and zero-energy selections. Take the cutoff limit at
each selected period before the period limit.

* [Gauge §1](gauge_weight.md)
  **b48862a87ad76d1e70707bb647f582671a73238f**.
* [Rows (1)–(3)](overlap_complete_breaking_dec26.md)
  **5a929d45142dc5b2042a37236fb186f63c0bc7cb**.
* [Supercurrent (9)–(9a)](overlap_supercurrent_separated_dec25.md)
  **c7243f773b7215c5e43a3654569860108ad099b8**.
* [Breaking Lemma 1](overlap_schedule_breaking_dec26.md)
  **0992360b2935d173f30409d694a615f25f76e188**.
* [Rotation §2](overlap_occupied_rotation_dec24.md)
  **9b74dea22bc3b6cf0aa8807c834afbf127780494**.
* [Spin Gaussian §6](overlap_spin_gaussian_dec25.md)
  **212e71e34a99046ca939b7b14b8947b2d1f4d4d5**.
* [Integration §2](overlap_order_integration_dec26.md)
  **b02b1eb09ca4622023ba5ec0ac1bf3cbfb7130e9**.
* [Step §2](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Fixed marks §§2–3](overlap_order_marks_dec26.md)
  **8f15ec7cbb92f9f578b34d0b69d17cec24aed34b**.
* [Products (2)–(7)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.

## 1. Which product is estimated

Use the two equations $\mathcal E_1,\mathcal E_2$, the six
parts $b_i$ and their sum $b$ of Rows (1)–(3), with the
internal contractions (9a) of Supercurrent. Multiply in
the indicated order of the centered letters $X$ on the
left of the occupied ket. Include any fixed list of
physical stencils of Fixed marks. Use distinct square-zero
sources of the parities of the fields. The masses, the
unmarked parameters and the vacuum normalization stay
fixed. The number $p$ of labels for this calculation is
fixed. Positions can coincide. There is no estimate here
uniform in the number of groups of breaking sources.

**Claim.** Breaking Lemma 1 applies simultaneously at all
these positions. For each coefficient the multilinear
startup estimate is Products (7) in the stated raw costs,
with a constant allowed to depend on the finite list.
There is one marked integrand with the original weight.
This claim concerns products of the rows. Composing
transposed variations instead would also differentiate
the other rows.

## 2. Repeated forces on one and the same plaquette

In this paragraph $f,w$ are the bump and its convolution
of Gauge §1. For any fixed word of $k$ left or right unit
derivatives, denoted by $\partial^k$, and $0<\epsilon<1$,
$$
 |\partial^k f|\le C_{k,\epsilon} f^{1-\epsilon},
 \qquad
 |\partial^k w|\le C_{k,\epsilon} w^{1-\epsilon}.                 \tag{1}
$$
Indeed on the positive set of the bump put
$t=1-240^2(2-\operatorname{Tr}U)$. The first bound follows
from bounded derivatives of $t$ and
$\sup_{0<t\le1}t^{-2k}\exp(-\epsilon/t)<\infty$.
At zero use flat extension. For the second differentiate
$f(U^{-1}V)$ inside the Haar integral. Since $0\le f\le1$
and Haar measure has mass one, concavity gives
$$
 \int f(V)f(U^{-1}V)^{1-\epsilon}\,dV
 \le \int \big(f(V)f(U^{-1}V)\big)^{1-\epsilon}\,dV
 \le w(U)^{1-\epsilon}.
$$
These estimates pass to a plaquette argument by the
chain rule and compactness, including repeated derivatives
of the same link.

Resolve each force into its incident unoriented faces
with the actual orientations of the link derivatives.
For $r$ occurrences at one face, on its positive set
the factor replacing the collar at that face is
$$
 w\prod_{\substack{1\le i\le r\\\mathrm{force\ occurrences}}}
              \mathcal X_i\log w
 =w^{1-r}\prod_{\substack{1\le i\le r\\\mathrm{force\ occurrences}}}
              \mathcal X_i w .                                   \tag{2}
$$
Here $\mathcal X_i$ is the corresponding link derivative
in Rows. After $k$ further derivatives every summand
has power $w^{1-j}$ and $j$ positive-order derivatives
of $w$, with $j\le r+k$. Derivatives of smooth external
coefficients have bounded factors. Choose
$\epsilon=1/(2(r+k+1))$ in (1). The bound for each
summand is $C_{r,k}w^{1-j\epsilon}\le C_{r,k}w^{1/2}$.
Thus (2) extends smoothly by zero. In a coordinate
segment from a zero to a positive point use the last
zero before that point. The increment of each derivative
is bounded by the segment length times the supremum of
the next derivatives on the positive subsegment. This
supremum tends to zero at the zero. Induct on the
order, also for zero sets with many components.

In the reference units of Supercurrent the absolute
price for the full marked face is therefore bounded by
$$
 C_{r,0}\,w(1)^{-1}
 \exp\!\left[-\tfrac12\beta_{\rm bare}
                     (2-\operatorname{Tr}U)\right].               \tag{3}
$$
The unaltered Wilson factor retains the two chord
estimates of Spin Gaussian §6 with the same collar
slope correction. On regular arguments the individual
force bounds of Breaking apply, since those plaquettes
lie in a fixed neighborhood of identity inside $w>0$.
Neither a reciprocal bound at the edge nor a second
copy of the face weight has been used.

## 3. Joint exceptional terms

Split at the prescribed good tests. On failure assign a
supplying flag by Fixed marks §2, keeping all other
tests. At every exceptional face collect **all** assigned
force factors there with its single weight before
estimating. This can be done before the expansion into
connected sets. For fixed face choices take coefficients
on the positive set by the ordinary product rule in the
square-zero sources, using (2) for the coefficient at
that face. The product over faces extends by zero with
the same coefficients by §2. Choices joined to a common
face have intersecting supports. In a factorization on
disjoint supports at most one component owns that face.
In products of independent copies in the connected
expansion do this separately in each copy. Thus the
estimate never splits a singular factor from its
supplying weight. The number of assignments of $r$ force
occurrences to incident faces is at most $6^r$ in four
dimensions.

For the overlap terms use Rotation §2. Form the blocks
of $T^k$ with $T=1-H^2/256$ and the fixed block length
$k$ there before taking absolute values. Keep the final
power of degree less than $k$ and the prefactor of the
sign series. With one end fixed the sum for a chain of
$n$ blocks is at most $C e^{-cn}$, or
$C_{J_N}e^{-cn/2}$ with the derivatives of Breaking
Lemma 1, also for the link variation of $D$. A varied
link in the interior anchors its affected block, so the
two remaining sums have fixed ends. There are at most
$n+2$ choices of the affected factor. The trace in
(9a) imposes a return and can be bounded by dropping
that return after anchoring. For a hit at a specified
failed site choose a block whose fixed neighborhood
contains it. This costs at most $C(1+n)$ and fixes
one of boundedly many possible positions there.
Summing both ways uses the row and column bounds in
Rotation. This also controls a hit when the original
stencil root is being summed.

A chain costs $C(1+n/b_N)$ cells in a connected cover,
by covering successive segments of length at most
$b_N$ along the chain. The support and move factors of
Fixed marks §3 are bounded by
$C_j(1+n)^{C_j}\exp(Cn/b_N)$ for $j=J_N$, including
the hit choice above. At the eventual starts the
remaining sum is bounded by
$$
 C_j\sum_{\substack{n\ge0\\\mathrm{block\ lengths}}}
                  (1+n)^{C_j}e^{-cn/4}<\infty .
$$
For several chains the product of these sums suffices,
even if all hit the same site. Keep all incidences until
assigning the flags. One coefficient has at most $p$
nonempty marked factors in total. Thus the powers of
$t_N^{-1}$ and the bare coupling on failed arguments,
after the ordinary stencil and profile costs are
extracted, cost at most $C_{j,p}(1+x_N)^{C_p}$ per
distinct flagged site, with $x_N$ the inverse coupling
of the schedule. With $m'$ sites the remaining price is
bounded by
$$
 \left[C_{j,p}(1+x_N)^{C_p}
                  \exp(-3 S_N^2/64+96\kappa)\right]^{m'} .         \tag{4}
$$
Here $\kappa$ is the collar slope of Step §2. A fixed
fraction of the startup gain absorbs the extra factors
by the delays of Integration and Step. This use of a
fixed number of labels precedes discarding the
restrictions in the majorant. There is no bound on
the number of roots within a fixed distance of a
failed site being applied to infinite stencils.

## 4. Multilinear estimate

At a shared exceptional component of the expansion
the ordinary absolute bound on the gauge factor is
replaced by (3)–(4), leaving the startup gain required
for the occupied-state changes and the attachments.
All regular factors have the single-stencil derivative
bounds by the product rule. Keep the same anchors,
the three ordered lists and the open-end sums of
Fixed marks §2. The concatenated derivative bound
on disjoint source lists in §3 there has constant
one even when their spatial arguments agree. In the
rooted tree sum distinguish an incident input for
the output placement. Each other input uses the hit
bound just proved. Removing the source radii as in
Products §3 now gives, for a partition of the label
set into $q\ge2$ nonempty parts $I_l$,
$$
 C_p\,p_{N-1}^{q-1}
 \prod_{\substack{1\le l\le q\\\mathrm{parts}}}|G_N(I_l)| ,        \tag{5}
$$
where $p_{N-1}$ is the scale polynomial there and
the top costs are raw stencil costs, including the
displayed scalar multipliers of each input. For a
linear combination use its displayed decomposition
at this step. Subsequent steps see ordinary arrays.
For $j$ odd labels put the coefficient in field order
with $(-1)^{j(j-1)/2}$ once for the whole list and
the permutation of the actual sources. Thus (5)
preserves the contractions within (9a) and introduces
no extra contact between two centered raw letters.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
