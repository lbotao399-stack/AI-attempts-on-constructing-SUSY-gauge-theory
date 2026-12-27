# The two lattice equations on one exponent with an arbitrary number of incident positions

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E10.2, E11, E12.2, E13.2, E14.2, E15.2 and E16.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **be3af37076c8dea55c7fe2ef6dc6b8e6380e25fe**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use Proposition 118.6 and Lemma 118.7 on pp. 954–955
and (126.22)–(126.25) on pp. 1038–1040. In the donor
the different sites in (126.22) have a separation.
The estimates at coincident positions below use
the adjoint extension in Products, with all its
hypotheses.

* [Equations §§1–4, (1)–(18a)](overlap_schedule_field_equations_dec26.md)
  **674823e519b703f01a1f50f78ac91f3258a65b38**.
* [Original deletions (1)–(5)](overlap_composite_contacts_dec25.md)
  **02e29204efe6f5ff3735143eb36d3046fb870056**.
* [Products (1)–(10)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Breaking §1 and (16)–(17)](overlap_schedule_breaking_dec26.md)
  **0992360b2935d173f30409d694a615f25f76e188**.
* [Single equation, separated estimate §§1–4](overlap_physical_current_deletions_dec26.md)
  **edab90a8a9682744de1942fb76ac6a3278f9a0cc**.
* [Step §§1–2, (1)–(5)](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Columns §§1–4, (1)–(8)](overlap_schedule_columns_dec26.md)
  **0af3494e8e99bbc22130965f8848da43fbe0af50**.
* [Fixed marks §§1–3](overlap_order_marks_dec26.md)
  **8f15ec7cbb92f9f578b34d0b69d17cec24aed34b**.
* [Reflection §5](overlap_schedule_reflection_dec26.md)
  **beb174559c379ad9e4ffc9b8e89671e49aeee1ba**.
* [Translations §§1–3](overlap_schedule_translations_dec26.md)
  **5f988c639db34254db83b538ce41e709b3d2a66e**.
* [Invariant fields §§1–4, (1)–(19)](overlap_fields_all_dimensions_dec25.md)
  **62a24320746e84e9a011578754baed6f9886bbbd**.

## 1. Microscopic data

Take the original massless Majorana adjoint overlap on
period $d$ with periodic SU(2) links, spin antiperiodic
on all four axes, trivial center background, all
saturated terms and one unmarked vacuum. The cutoff
is $N$ on the common schedule. Use $a_s$ for the
spacing at level $s$, $M_{i,s}=a_i/a_s$ and $M=M_{0,N}$.
Keep the fitted coupling and the scalar correction of
Translations (5). We use fixed lists of arbitrary
finite length and dimension. Every estimate below is
conditional on the cited adjoint estimates.

The question is what replaces a **whole** occurrence
of a lattice equation after using it on the remaining
sources. We need this repeatedly, including on
equations obtained by projection in a larger
coincidence. The single-current case and the raw
conditioning argument were developed in parallel by
OpenAI Dot. See [its one-field argument](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/929e094582508dafb64cd87407cc6f66133b8c20/n1/research/overlap_adjoint_20261205/np-direct-common-high-local-action-dec27.md)
**1bd5e2ec44fcee0f50d60d6c0bfb3c8c9e0f73e1** and
[the recursive version](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e52652c58679386a3af10526480e5b6f0ceb40de/n1/research/overlap_adjoint_20261205/np-arbitrary-current-profile-FE18-contacts-dec27.md)
**ebeeda131917775b741a65a833f7f022eb3bb0bd**.
We give the argument here directly from the inputs
on main for all three kinds of rows of Equations (1).

For a set $I$ of incident field positions of
total weights $\Delta_i$ write, as in Products,
$$
         w_I=4+\sum_{\substack{i\in I\\\mathrm{labels}}}(\Delta_i-4).
                                                                    \tag{1}
$$
A total weight includes any derivatives on the test.
Use $S$ for the actual microscopic exponent of Products
with numerical correction, and $S_I$ for its coefficient
on $I$. It has no source-free term. We use centered
operator coordinates $X$, the exterior letters of
Original deletions §1, and left derivatives $\partial_l$
in the full site-spin-color index $l$. The sources
have the parities of their fields and square zero.
Their products are in the order of the original list.
Use the combined algebra, moving a source through
an odd slot with its actual sign. Thus $S$ is even.
Factors referring to physical field order are converted
as in Equations §2 and Reflection §5 at the end.

In $S_I$ the field part is a sum over microscopic
roots of single finite stencils with diagonal
derivatives of the tests. Its per-root raw cost in
the norm of Products, for every $\epsilon>0$, is
$$
                      C_{\epsilon,I}M^{w_I-4+\epsilon}.             \tag{2}
$$
This is Products (3), (4), (6) at $N$ in units
$\rho_N=b_N^2a_N$ with $b_N=\lceil(\log x_N)^2\rceil$
for the schedule parameter $x_N$. For a field on
a test derivative use the same estimate at the
weight without the derivative and pay $\rho_N^{-1}$
per derivative. Use separate summands for the
components in a fixed basis. An allowed nonscalar
stencil of weight $w$ has at most $w_I-w$ test
derivatives. All explicit scalar terms, including
the correction, have zero field and link derivatives.
No derivative of the coefficients of the fitted map
is taken.

## 2. Exact replacement

A distinguished block $A$ already contains the
equation position. Its assigned weight is $w_A$
from (1), allowing the initial weight to be any
top of the right parity. Use a linear combination
of the rows $\mathcal R_i$ of Equations (2), (4),
(5). Its profile is a diagonal derivative in the
positions of $A$, possibly with further centered
differences as in that note. After any physical
derivatives are put in microscopic units assume
the coefficients, including fixed reference
factors, cost at most
$$
                   C_{\epsilon,A}M^{w_A-4+\epsilon}.                \tag{3}
$$
The rows have fixed stencil types and a bounded
number of test differences and derivatives. Use the
actual shifts in the centered differences. In particular
one must not identify a finite difference with a test
derivative. The third row vanishes after site summation
for every such profile with the given transitions.

Apply Equations (17) to this combination, with
$\delta$ the corresponding operator (16) on the
right. For the other sources use $e^S$ and allow
an exterior word $W$ at the distance of Equations
Lemma 2(b) from the supports at $A$. There is no
separation condition on the positions of $S$ within
the active list. The operation on the exponential
has the polynomial form
$$
       \delta e^S=K e^S,\qquad
       K=\delta S+
          \sum_{\substack{l,m\\\mathrm{slot\ coordinates}}}
                  \mathsf B_{lm}\,(\partial_l S)(\partial_m S).             \tag{4}
$$
Here $\mathsf B_{lm}$ is the coefficient of
$\partial_l\partial_m$ in (16) of Equations, given for a
gauge row at a site, before multiplying the external
profile and the row coefficient, by
$$
     -\tfrac{g^2}{4}h^{-k}t_N^{-n}\,\mathsf P^a B_{lm},
             \qquad B=\dot D C^{-1}.
$$
In $B$, $D$ is the overlap, the dot is the link
derivative of the indicated color $a$ and direction,
and $C$ is the charge matrix. The color contraction,
stencil $\mathsf P^a$, numbers of clovers and letters
and factors $h,t_N,g$ are exactly those of Equations
(4), (16). The gluino row has no second derivative.
Indeed $\partial_m e^S=(\partial_m S)e^S$ and
$$
    \partial_l\partial_m e^S=
          \big(\partial_l\partial_m S
                    -(\partial_m S)(\partial_l S)\big)e^S .
$$
The two first derivatives of $S$ are odd. This
gives the order in (4), including both ordered splits
of a set into two nonempty pieces with no additional
division by two. It retains the term with one
deletion on $\mathsf P^a$ and one on $S$ in
$\delta S$. The force acts by differentiation of
the weight itself at a collar zero.

For clarity, write $p$ for the row parity and
$b_I$ for the parity of the sources in $I$.
Strip from a coefficient of $K$ the sign
$(-1)^{p b_I}$ that results from commuting the
row operation past these sources. For an ordered
split $I=I_1\sqcup I_2$ let $\epsilon(I_1,I_2)$
be the sign of the shuffle of sources to their
order on $I$. Then the product of the two
differentiated coefficients in (4) has sign
$$
        \epsilon(I_1,I_2)(-1)^{b_{I_1}b_{I_2}+b_{I_1}}.             \tag{5}
$$
Each derivative passes the sources of its own set.
The sources of $I_2$ then cross parity $1+b_{I_1}$,
and those of both sets cross $\mathsf B_{lm}$ of parity $p$.
For $K_{I_1}(e^S)_{I_2}$ the corresponding sign after
stripping is $\epsilon(I_1,I_2)(-1)^{b_{I_1}b_{I_2}}$.
When the row already carries external labels of $A$,
put their source monomial on the left first, then
apply its shuffle too. These rules are before the
single conversion to the ordered observable.

## 3. One root for all the incident positions

Fix nonempty $I$ in (4). The resulting raw
insertion on $A\cup I$ has one assigned root, a
connected recorded support including every test
address, and cost at most
$$
                 C_{\epsilon,A,I} M^{w_{A\cup I}-4+\epsilon}         \tag{6}
$$
per root in Columns §1, before adding the other
labels of the exponential. For scalar entries one
can take out the value at identity as in Fixed
marks, retaining its test addresses and norm.
Separate that field-independent summand. A pure
gauge term remains subject to the same link tests.
There is no minimum value of $w_{A\cup I}$ needed
for (6).

To prove this, anchor at the row site. All fixed
stencils of the row lie within a bounded number of
bonds, with a bound depending on the chosen types.
A derivative of a physical coefficient in $S_I$
is subject to the following alternatives.

* For a direct link derivative the differentiated
  link must be in its compact stencil. The possible
  positions are within a fixed distance of the
  varied link, also for a transporter derivative.
* For the gluino equation the deleted endpoint
  lies in the physical stencil and the first end
  of the kernel $(1-D)C^{-1}$ is fixed by the row,
  including its transported differences.
* In the gauge equation the endpoint $l$ in
  $(\dot D X)_l$ is in the physical stencil,
  the second end can survive as a slot, and the
  differentiated link is fixed by the row. For
  $B_{lm}$ the ends are either at $\mathsf P^a$
  and one incident stencil, twice at one incident
  stencil or at the two stencils of (4). The two
  endpoints belong to the **same** chain through
  the varied link. Multiplication by $C^{-1}$ is
  site diagonal.

Use the blocks of Breaking Lemma 1 for the overlap
kernel and its link derivative. For $n'$ blocks the
fixed-end estimate through $J_N+1$ link derivatives
is $C_{J_N}e^{-c n'/2}$, including the ordinary
exceptional tests. When only the varied link is
fixed, sum first over one end within distance
$C(1+n')$ of it. Then use that estimate. Even
allowing two further root sums over the incident
stencils gives at most $C(1+n')^{12}$ choices.
These counts include periodic copies by counting
in a lift. Retain each transition sign and the
actual profile positions on the torus. No
constant spin test on the full torus is required.
This argument uses the absolute sums **after**
forming the blocks.

The cover has at most $C(1+n'/b_N)$ balls from
the chain and the fixed stencils. The extra
weight from every fixed output reserve needed on
this first input is at most $\exp(C+C n'/b_N)$.
Moving the anchor and retaining all moments and
derivative directions cost $(1+n')^{C_{J_N}}$
times a scale polynomial as in Fixed marks §3.
The exponential in the preceding paragraph pays
these costs by the delays of Step (3)–(4).
Only fixed powers of $b_N$ are needed for the
profile units for this list. The test supremum is
taken on the full lifted support of every term.
In particular (6) holds with the addresses
distinct even though their test arguments may
subsequently be equal.

For the direct link derivative we need up to
$J_N+2$ derivatives on a finite stencil, including
the derivative in (16). A product of a fixed
number of compact link matrices and their
inverses has bound $C^{J_N+3}(J_N+3)!$ in the
normalized directions up to this order times
the fixed powers of $t_N^{-1}$ from normalization
and the extra unscaled derivative. This follows
from the product rule and the analytic link
coordinates in the good neighborhood. The
alignment polynomials for direction changes are
those just counted. Since $J_N\le L(J_N)$ and
Step (3) holds, this factorial, the fixed powers
of $t_N^{-1}$, the slot factors $h_N^{\pm1}$
at a fixed number of changed slots and the
fixed powers of the scale polynomials together
cost at most $C_\eta M^\eta$ for every $\eta>0$.
This extra derivative is taken only on the
microscopic stencil. The differentiated kernel
already has its bound from Breaking. There is
no derivative of a step with a discontinuous test.

For a failure use the original split and retain
every supplying flag and negative test. The
merged occurrence is present at most once.
Use Equations Lemma 2(a), including its collar
correction with cost $e^{-c S_N^2}$ on a failed
test, and the finite multiplicity bound of
Products §3 on the other occurrences. Each
additional differentiated stencil in the one
occurrence uses its compact value bound there,
with at most a fixed power of $t_N^{-1}$.
The sum over long displacements is already
paid by the chain. This allows the same
startup and one-occurrence bounds in the
presence of the other labels. Applying (2)
and (3) with smaller exponents proves (6),
since for every partition of $I$ into the
one or two incident sets $I_j$,
$$
           w_A-4+\sum_{\substack{j\\\mathrm{incident\ sets}}}
                 (w_{I_j}-4)=w_{A\cup I}-4 .
$$

## 4. The exterior word

Use (4) inside the exact identity (17) of
Equations on $e^S W$. Terms with one or
two differentiations of $W$ cost at most
$$
                 C_{W,d} a_N^{-C} e^{-c\delta_0/a_N}                \tag{7}
$$
for fixed smooth tests and fixed positive
exterior distance $\delta_0$. Indeed a direct
link derivative of $W$ is absent for large
$N$ by the read margin. In a cross deletion,
the endpoint in $W$ alone forces the
connecting chain from the row, even when the
other end is in $S$. Every microscopic
coefficient of the other factors, including the
subtractions, has at most polynomial growth in
$M$ by Products (6), (8) and the root count.
This applies to the average in Translations
(5) as well. Use the absolute integral bound
of Single equation §§1–4 on the remaining
ordered words. Integrate the unused conditional
draws first for an auxiliary observation.
This proves (7) at fixed period after the
vacuum onset. The constants in (7) may use
finitely many profile seminorms. An additional
common polynomial multiplier on the rows
would affect only the polynomial in (7).

Thus under the expectation an equation times
the completed product can be replaced by
$K e^S$ with error (7). Each new term uses
**strictly more** positions, since $K$ has
no constant coefficient. The derivatives in
this step see only the untouched $S$ and $W$.
In particular when the operation is used
again on a new equation from a projection,
one does not differentiate an earlier
chain. The conclusion is for local polynomial
products, with the stated exterior margins.
There is no integration by parts on an
arbitrary Borel measurement at a varied link.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
