# A signed bound on a pair of centered endpoints with a short connector

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E13.2, with E07.2 and E12.2 inputs.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **3cd1e70857059c08f0d5b1acd38c6cfa0446986a**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use §§10–12 and Proposition 118.6 and Lemma 118.7, pp. 954–955,
with the actual adjoint inputs of Step. The estimate on the
two endpoints is after integration to a fixed level.

* [Source (1)–(6)](overlap_coincident_marks_source_dec26.md)
  **4a7b02bd999b354ad9bae84ba4b2abece8858b4b**.
* [Variation §§1–2](overlap_coincident_marks_variation_dec26.md)
  **160edd862a88a456cf51389ea0c8aa5386b84e91**.
* [Local §2](overlap_joint_schedule_local_dec26.md)
  **b2fa9955f2a05b98345fa2e6112b989148dfae21**.
* [Widths §2](overlap_division_widths_dec25.md)
  **9bf16fb3d6a8b0ed05467a775553da470bc5698c**.
* [Raw marks §§2–4](overlap_order_marks_dec26.md)
  **8f15ec7cbb92f9f578b34d0b69d17cec24aed34b**.
* [Integration §§1–4](overlap_order_integration_dec26.md)
  **b02b1eb09ca4622023ba5ec0ac1bf3cbfb7130e9**.
* [Step §§1–2](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Products (3)–(12)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Limits (1)](overlap_schedule_limits_dec26.md)
  **6cb1cb6755310124994ad9b99596bf95b2c66336**.
* [Graph (4)](overlap_microscopic_marks_graph_dec26.md)
  **634e9b24acb79b9589793c1cc9b97306c9a27d8e**.
* [Line §§3–4](overlap_physical_current_line_dec26.md)
  **033ce6d20691f5d7dcf0cb69eda3142b63755f15**.

## 1. The range of the estimate

Use the trajectory and hypotheses of Source, including both
microscopic current marks, their original scalar and field
subtractions, and the fixed observing level $s$ and period $d$.
Keep the full undivided polynomial, the all-antiperiodic
massless spin and periodic SU(2) links in the trivial center
background. Write $a=a_N$, $M=M_{0,N}=a_0/a$ and $y=x_N$
as in Step. In (4) of Source the measured width has $b=u/a$.
The cover radius at the microscopic level is instead
$b_N=\lceil(\log y)^2\rceil$. Put
$$
             h_*=\lceil y(\log y)^{3/2}\rceil .
$$
For the part of Source (4) on $\max(l_z,l_{z'})<h_*$,
denoted here by $D^{<}_{\alpha\beta}$, we have for every
$\epsilon>0$
$$
       \boxed{\displaystyle
               \|D^{<}_{\alpha\beta}\|_{\rm TV}
                        \le C_{d,s,u,\epsilon}a^{1-\epsilon}.}      \tag{1}
$$
This is variation on the **retained** arguments $A$.
The estimate allows arbitrary bounded numerical coefficients,
of modulus at most one, on the ordered pairs. It also holds
with the same initial ordered word read against the full
exterior output at $s$. In this version the two extra
microscopic slots and the auxiliary output use the centered
convention without any mixed fine contractions. The factor
in (4) of Source is $b^{-5}/3$ throughout.

## 2. The extra insertion

At each ordered pair take the two centered raw letters on
the left of the ket in the indicated source order. Contract
their adjoint colors by $Q_{v,z}^{T}Q_{v,z'}$ as in Source.
Attach to their sum a single even square-zero variable.
Together the transports and slots form one invariant
insertion. Indeed the two adjoint rotations at $v$ cancel
by the real color metric and the remaining rotations
cancel the two at the slots. The translations at a spin
seam carry the original signs. There is no restriction
on the distance to the two current stencils. Include the
variable additively in the starting exponent of Products
with no initial mixed term. By Raw marks §2 its coefficient
with the two physical labels is precisely the combined
centered insertion of Source (4), including the term using
the two-label counterterm. In particular no contraction
has been added between either endpoint and the currents.

At $N$ the two remaining paths have total length at most
$2h_*$. Split the walk from $z$ through $v$ to $z'$ into
pieces of length at most $b_N$ and include all incident
tests. As in Widths §2, a connected cover has size at most
$C(1+h_*/b_N)$. This includes the two endpoint reads,
also when a path is empty. Even at the same site one
uses the actual exterior product, zero on a repeated
coordinate after expansion. At fixed first endpoint
there are at most $(1+4h_*)^4$ second endpoints, and at
a specified hit at most $(1+C h_*)^8$ choices of the two.
The paths themselves are fixed by the endpoints.

Use the evaluated norms with six link derivatives and
two powers of displacement from Local §2. On good
arguments the transporter is bounded in operator norm
by one. A differentiated factor or its inverse costs
at most a constant per derivative times
$t_N(1+2h_*)^2$ per direction. Distribution over the
positions therefore costs through order six at most
$C(1+h_*)^{18}$, using $t_N\le1$. Include the moment
$(1+2h_*)^2$ once and the slot weights $h_N^2$ of
Step (1). Here the symbol $h_N$ denotes that weight,
unrelated to the length $h_*$. The initial two slots
have no inverse coupling. On failed arguments the same
bounded products have the value estimate. We keep
the complete stencil, its tests and the multiplicities
of all the original occurrences.

A fixed reserve on the cover, the preceding polynomials,
all first-step scale polynomials and the sums over second
endpoints can be charged to one factor $Q_N$ satisfying
$$
    \log Q_N\le C'_j\big(1+\log(1+y)+h_*/b_N\big)
                  +C(1+\log\log y)^3=o(\log M),\qquad j=J_N.       \tag{2}
$$
Indeed Step (3)–(4) applies to the fixed increases of
the constants in Local (6), and
$h_*/b_N\le C y/\sqrt{\log y}$, while
$y=x+(11/(3\pi^2))\log M$. The first slot weight in
(2) is harmless by the same delay.

For clarity, the initial splitting in (2) needs no
vanishing at the identity for the transporter. Keep the
whole two-letter term on the good stencil and the whole
term with the complementary predicate on the failed
stencil. A failed increment meets a supplying assigned
set. Join it, with all intersecting increments and
packing entries, by the connected-component rule of
Widths §2. All assignments and all remaining good tests
are retained. In the other direction the selected
increments and the old packing are recovered by their
labels and actual predicates. The moment and derivative
costs of changing anchors are polynomial in the joined
diameter, with the spare exponential on the old packing
and (2) on the new support. The raw word has just two
slots, with their full list labels in any contractions,
so the send and acceptance estimates of Integration §4
are unchanged as in Raw marks §2. A failed physical
clover in the same selection retains its original gain
and cost from that section. No clover multiplicity is
charged for the length of the connector.

More explicitly, for the initial absolute estimate only,
divide the increments for the extra variable by
$Q_N b^{-5}$, with $Q_N$ enlarged as in (2) to
bound their hit by $(1+y)^{-20}$ with all requested
reserves. Use separate small radii for the finitely
many physical labels as in Local §2. The old packing
also has this hit after retaining a fraction of the
flag gain. At cover $n$ the unordered child sum then
costs at most
$\exp(C(1+b_N)^4 n(1+y)^{-20})\le e^n$.
Induct on the tree height, spending one spare cover
unit at each vertex, and undo the radii on the
specified coefficient. This proof can be rooted
at the extra occurrence and summed over all of its
first endpoints. There are at most $(d/a)^4$ such
endpoints. Thus including the original coefficient
and all first-step losses, the cost supplied by
that occurrence is at most
$$
             C(d/a)^4 Q_N b^{-5}\le C_\delta M^{-1+\delta}
                           \qquad(\delta>0).                        \tag{3}
$$
The estimate uses the smooth product itself on the
whole group. Indicators are used only on their actual
branch, with hard arguments held as in Integration §3.

## 3. Propagation and the scalar

Use only the terms linear in the extra variable.
The pure physical arrays, obtained by setting it to
zero, are exactly those of Products (3)–(6), since
the extraction, integration and restoration restrict
to sublists. In particular the *combined* nonscalar
entry of the pair has the per-root bound (6), on
evaluated profiles, also in its upward compensation.
For the physical singletons and pair those bounds
are at most a constant, taking the loss below $1/2$.
The corresponding physical scalar retained in the
exponent is the actual one of Products §4. It
is kept outside every subsequent integration.

For each connected array with the extra variable sum
over all roots, allowing any subset of the two
physical marks. Count its new scalar in the same
estimate at the step of extraction. The first step
has (3), also for an attachment to the physical
inputs by Products (7) with the distinguished
summation of Raw marks §3. On later steps, linear
propagation has factor at most $C_j L^{-3}$ by
Local §2, including the stronger odd case. There
is no child count since the input cost has already
been summed over roots. This bound is for the
remaining nonscalar entry with the scalar removed
at each step. It is at most one by Local (4) on
the late levels, with only a fixed possible factor
at earlier levels.

At any forcing there is precisely one part carrying
the extra variable. Use its total root sum and
the per-root bounds just stated on every other
part in Products (7). This use of (7) follows by
rooting both tree sums and the exclusion restoration
at that unique part, as in Raw marks §3. The single
step costs at most a fixed product of scale
polynomials and constants. There are at most two
such forcings on the chain from the extra occurrence
to the output since each consumes at least one
of the two other labels. There are at most
$(1+N)^2$ choices of those steps and one further
sum for the extraction of the scalar, with
$N\le\log M/\log 3$. Each finite product of the
step losses costs at most $C_\delta M^\delta$
for every $\delta>0$ by Step (3)–(4). Thus the
same bound as (3), after distributing the losses,
holds for the arrays and their accumulated scalar
through the fixed level $s$. There is **no**
subtraction for a scalar involving the extra variable.

Finally in the coefficient of the restored exponential
and packing at $s$ there is exactly one part with
this variable. The remaining pure physical entries
and scalar remainders are bounded in the absolute
sum used in Limits (1), by Products (6), (9)
and the finitely many pending scalar terms below
$s$. This retains the cancellation of the physical
scalar even in terms where the extra variable
itself has become a number. Taking the original
vacuum denominator once and using the same unmarked
bound as in Limits (1) gives (1) before any choice
of exterior bra at this level. Integrating lower
probability draws and projecting to empty output
proves the stated bound on $A$. The argument also
permits the bounded numerical changes of physical
coordinates of Line.

The exponent in (2) would no longer be negligible
for the full $D_*=\lceil y^6\rceil$ of Source.
Equation (1) therefore leaves the interval
$h_*\le\max(l_z,l_{z'})<D_*$ in that formula.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
