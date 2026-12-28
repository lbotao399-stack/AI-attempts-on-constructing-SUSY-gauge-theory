# A retained exterior vector with one comparison error and an optional microscopic row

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

* [Interval (1)–(3)](overlap_window_interval_dec28.md)
  **813d57fed03586e065210e45446d9dc5c73369c2**.
* [Joined §§1–2](overlap_window_joined_dec28.md)
  **3d2c3a4e01ddec1c6dc19bc15b65e5a335cc0e6b**.
* [Gain §§1–2](overlap_window_gain_dec28.md)
  **b22d6216e7af67f689ecfa384c6203fe47a5f08b**.
* [Product (2)–(9)](overlap_window_product_dec28.md)
  **4774b4c3854cf5ecaeb64a7b9c8e9f87d5cc4264**.
* [Pin §1](overlap_window_pin_dec28.md)
  **2086c159a64fd006823f4f9ff6baa161dc4a0755**.
* [Running (1), (3)–(7)](overlap_order_running_dec26.md)
  **ba6bc61899545c7db2ba84f64bdcf0d81f561da5**.
* [Step §§1–4](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Square (1)](overlap_division_square_dec24.md)
  **d9abbdc1ba3f43b8fa719d4d302433128f12b480**.
* [Retained (1)–(2)](overlap_division_retained_dec24.md)
  **59e21bc5fe4d4585840a014a9160bcfbcc16b8d2**.
* [Variation (1) and §4](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Words (1)–(3)](overlap_occupied_words_dec24.md)
  **72170af7001bbbb355ebe1409d7f09eb4df5b1f1**.
* [Chain (4)](overlap_occupied_chain_dec24.md)
  **c9c0d637e7553f0a75746d932f12cff6a0d4211e**.

## 1. What we need from the two-label comparison

Use the final constant interval and conventions of
Interval §1, with $s$ fixed on that interval, $a=a_N$,
and $F=B-T$ on the output at $s$. Denote the original
unnormalized gauge and history integration **before** the
vacuum Pfaffian by $d\mu$ and let
$$
             [Y]=\mathcal Z^{-1}\int Y\,d\mu .
$$
The single divisor $\mathcal Z$ is unchanged on all
rank strata. Thus $[p_0]=1$ for the empty coefficient.
The symbol $[\,\cdot\,]$ does not denote a probability
on links. Put $P_N=C(1+N)^M$ for a polynomial bound,
allowed to increase a fixed finite number of times.
Write $\varepsilon_N$ for a cost bounded by
$C_b(1+N)^{-b}$ for every fixed $b>0$. This class
is stable under those increases and square roots.

For chiral microscopic rows $I$ on a draw let
$\mathcal W_s(I)$ be the coefficient vector on the
whole original $B$ as in Retained §1. Its component
on any ordered set of output indices is the
**undivided centered word**, in order $I$ followed
by those rows of $B$. In particular the empty
component can be zero when the vector is nonzero.
In $P_s(I)$ sum the signed complete pairs of $I$
together with all subsets of the original output
lines. Use the first coordinate on an output line,
then its partner, with the sign of the line.
All terms are nonnegative, pointwise, by Square.
Here and below a microscopic line $e$ runs through
the first coordinate of every site, color and Weyl
spin pair. Its partner is $e'=\bar e J_{\rm spin}$.

For any coordinate row $f$ of $F$ the following
estimates hold on this interval:
$$
 \begin{aligned}
 [P_s(\varnothing)]&\le C,&
          a\sum_e[P_s(e)]&\le P_N,\\
 [P_s(f)]&\le\varepsilon_N,&
          a\sum_e[P_s(f,e)]&\le\varepsilon_N .                     \tag{1}
 \end{aligned}
$$
In the two sums take both signs of $e$. One can
restrict any of the nonnegative sums afterwards.
This strengthens the one-square conclusion of Gain
by retaining **every** other output slot.

## 2. Propagating a complete pair on this interval

For the optional extra label $m'$ take the **unmasked**
microscopic insertion
$$
       a\sum_{x\ \mathrm{fine}} Z_\tau(x;N),\qquad \tau=\pm1,
$$
where $Z_\tau$ is the signed pair in Joined (1),
with all three colors. The coefficient $a$ here is a
weight for a sum of squares. We are not using a
physical mass derivative with this normalization.
Both signs are of charge two modulo four. At step
$k$ let $D_k(m')$ be its per-anchor cost with its
positions summed. We need only
$$
                    D_k(m')\le P_N L^{s-k}
                    \qquad(s\le k\le N).                          \tag{2}
$$
Here is the verification for the chosen unmarked
representative. Use the linear dimension-three
column of Running §2 in the representation with
the same signed placements as its (3)–(4).
The steps from $N$ through $k$ have one order
and the same slot weight. The hypotheses on
regular derivatives, wave mesh and allowed
periods for this use were checked in Interval §3.
At constant profile the sum over descendants
has no profile replacement error. The normalized
column has bounded anchored norm, including the
first raw step, by Running §§2–3. Per step the
$L^4$ children and the $L^{-3}$ of this column
leave $L$, times its actual two-orientation
matrix in the units of (7) there. This is also
the counting identity Pin (2). For clarity,
the wrong integer piece in Running §2 has the
compulsory-seed bound $C e^{-c S_k^2}$ at the
current level. The factor on four unmarked
slots is $O_J(L^{-2})$ plus the small error,
and the zero-reading part of the marked
column has multiplier $C_J/L$. Consequently
the summable orientation error there applies
in the present placements. The product of
the main eigenvalues is bounded by
$C\beta_N/\beta_k$ by Running (1), using
the unfinished interval from the bare end.
For this bound even a bounded error in its
logarithm suffices. In particular the proof
uses the one-step comparison and summation
in Running §§2–4, without the restrictions
on separated probes for its (2). The single
scalar is absent by charge. This gives
$C a L^{N-k}\beta_N/\beta_k\le P_N L^{s-k}$.
Any fixed letter-unit conversion, including
the two powers of $h$, costs a constant.
Changing $m'$ to the empty list will mean
simply omitting this variable.

## 3. Keeping the whole output

Place the two free measured indices of Joined
on the same ket with or without $m'$. Use the
representation of Joined §1 verbatim. Moving
a chosen raw summand by Product (2) acts on
the entire ket under it. Before moving it one
may interchange raw letters with their signs,
never a raw and a projected letter by that rule.
The two choices of observed product are made
independently, then combined at $u$ with the
actual left multiplier $M_u$. This acts also
on all joint increments. The sign from moving
the two odd parameters past the raw slots is
minus. On reporting the ordered coefficient it
is undone once. The two complete lines commute
as blocks. In particular the signs for a reading
of the two complete pairs are $\sigma\tau$
where $\sigma$ is the chirality of $f$. There
is no assumption that $\tau=-\sigma$.

The bounds Joined (2), (4) hold with $\eta=1/32$
after the choices of Interval. In detail the
one-mark free column receives $L^{3/2}$ times a
probability average and at least the open cost
$C_J L^{-3/2}$. In the two-mark norm the first
root is fixed and the other summed. The second
probability sum is still exactly $L^{-4}$,
leaving $C_J/L$ including for a scalar with
two free indices. The original-trivialization
sensitivity bound in Joined applies in the
restricted six-derivative norm. All changes
in guards and fixed offsets described in
Interval §3 affect the small errors or the
pre-ratio constant. The multilinear remainder
uses a single scale polynomial per proper
partition, just as in Joined. This counting
allows an identical pair of measured sites
and all repeated paths. The charge condition
for a scalar depends only on the residue
modulo four, unchanged for the other choice
of $\tau$. These bounds therefore include
terms already carrying both measurements
before taking the difference.

For completeness, the sums in Gain (1)–(3)
now use $L^{s-k}$ at level $k$ for the label
$m'$. The upper bounds on the sets $i,im',12,12m'$
for $u\le k\le N$ are respectively
$$
                 C,\quad P_N L^{s-k},\quad
                 P_N,\quad P_N L^{s-k}.
$$
The ratios after these weights on the three
joined homogeneities are $L^{-1+\eta}$,
$L^{-1+\eta}$ and $L^{-2+\eta}$. Each proper
partition with $m'$ already has its mesh
factor by (2) or a smaller subset estimate.
On $[r,u]$ multiply all four bounds by
$L^{-3(u-k)/4}$. The first follows from
Interval §3 and the three homogeneous ratios
increase by $L^{3/4}$, remaining strictly below
one. Every forcing term contains at least one
measured index. At $k\le r$ bound every term
with such an index by
$$
                  P_N L^{-3(u-r)/4+2\eta(r-k)} .
$$
The homogeneous ratio now costs at most
$L^{-\eta}$. In a proper partition at least
one subset carries the displayed power, any
further such power being at most one. Thus
induction on the three subset sizes incurs
only finitely many increases of $P_N$.
At $s$ this is at most $P_N L^{-u/4}$.
The same proof with no extra label uses just
the two singletons and their joined term.

Evaluate by the **complete-line row** of Retained
(1) at $s$ instead of the empty bra used in
Gain §2. It has norm $2^{3V_s}$, a constant
here. Each term of the evaluated coefficient
contains a measured factor with the last
bound just proved. The other displayed costs
are polynomial. The absolute unmarked sums at
$s$ and the comparison of $e^{u_s}$ with
$\mathcal Z$ cost a fixed constant by Variation
§4, Step (5) and Common (3). Here $u_s$ denotes
the unmarked scalar. In applying this estimate
we have integrated the paired expression on
the actual joint law. No absolute value was
taken on each cross term of the difference
before that operation. By the intertwining
in Interval, the partner of $f$ is precisely
the pullback of its output partner by $F$.
Chain (4) on the entire ket and the two signs
just described therefore give exactly the
second line of (1) after summing the two
choices of $\tau$. Without the measured marks
the unmarked bound and (2) give the first
line by the same evaluation.

## 4. A square root estimate in counting norm

For $I$ empty or a single chiral row $f$,
let $S_s(I)$ denote
$$
    S_s(I)=
     [\|\mathcal W_s(I)\|]
     +\sqrt a\left[
          \left(\sum_{i\ \mathrm{fine\ coordinates}}
                      \|\mathcal W_s(I,i)\|^2\right)^{1/2}
              \right].                                             \tag{3}
$$
The index $i$ now ranges over **both** coordinates
on every line. Retained (1) at fixed links, applied
to $I,e$, bounds the sum under the square root
by the sum over the two complementary assignments
of each label. The entire line $e$ occurs on
exactly one side, so the sum on $e$ acts on
just that side. The partner in a complete
pair is already included. Taking square roots
and using Cauchy–Schwarz gives
$$
 \begin{aligned}
 S_s(f)\le{}&
  \sqrt{2[P_s(f)][P_s(\varnothing)]}\\
 &+\sqrt{2[P_s(f)]\,a\sum_e[P_s(e)]}
  +\sqrt{2[P_s(\varnothing)]\,a\sum_e[P_s(f,e)]}.                    \tag{4}
 \end{aligned}
$$
In particular (1) gives $S_s(f)\le\varepsilon_N$
for every coordinate of the comparison error.
The same implication holds for another row with
the two small bounds in (1). The estimate is
already on an integral of an **absolute norm**,
so bounded history factors are allowed here.
One may take linear combinations afterwards,
including a bounded number of lower pullbacks
by $B_{t,s}$ with their actual coefficients.
For example an arbitrary component of
$\mathcal W_s(I,i)$ on a list of such original
rows is bounded by its Hilbert norm times the
product of their fixed row costs. This follows
by the exterior Gram bound on the pullbacks
at $s$. It does not invoke positivity of a
modified gauge law.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
