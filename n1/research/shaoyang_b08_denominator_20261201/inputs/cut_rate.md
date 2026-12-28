# Complete electric column and the original one-third thermal cut

30 November 2026, Asia/Shanghai. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root`.
Task `cliff40-15`, Issue 149, original Wilson–Majorana B08.3.
Input direct Ward branch: PR 221, `673c63e3422c158c5b1def06541a77e08d8e5579`.
Imported forest input: PR 207, `9b2b66c2bf155a6590552a8bd86e509806048b42`.

This proof uses the original notation of PR 207
`reviews/forest_current_columns.md`: `V=N^3`, the potential-centered
`T=MKM`, `M=(vF_m^{can})^{1/2}`, the kinetic-centered `S=K^{1/2}M^2K^{1/2}`,
the polar unitary `U`, `rho=T^N/Z_N`, and `Y=log(C_T/T)`.
The one-particle matrix called `S` in the companion locality proof is
used only inside that proof; it is not identified with this transfer.
All physical input states and all kinematic outputs of charged factors
are retained. All four original current outputs are included.

## 1. The complete first-order source

For one original coherent row, retain exactly

\[
 Q^E=\frac1\beta M^{-1}\{D,MBM\}M^{-1},
 \qquad B=M^{-1}vF_m^{\rm can}[\lambda]M^{-1}.
\tag{1}
\]

The original `D=L_e^j+R_{e'}^j` acts on the outgoing and incoming
links. Both original coherent orders, their spinor dictionary, the
`gamma_0 gamma_i` contractions, and the sums over all sites, spatial
directions and colors are part of the full `Q_alpha^E`. Express a right
derivative in the original left frame when collecting the differential
coefficients; its adjoint-rotation coefficient and its derivatives are
then retained. This merely changes the basis of the same tangent space.

The exact coefficient identity from the companion locality proof is

\[
 M^{-1}\{D,MBM\}M^{-1}
 =2BD+(DB)+M^{-1}(DM)B-B(DM)M^{-1}.
\tag{2}
\]

Here `(DB)` and `(DM)` are multiplication derivatives. In the last
two terms the scalar `D log(v)/2` cancels. The remaining coefficients
are the complete Gaussian connection: their degrees in the original
canonical anticommutation generators are one and three. The pairing
blocks are retained. No density contact is removed.

The companion locality theorem supplies a fixed positive exponential
decay rate, independent of volume, for every normalized linear row,
its first two link derivatives, and the Gaussian connection and its
first derivative. Its proof starts from the actual `B_m,A_can` and
their complete positive one-particle conjugation matrix. Thus the
coefficients in (2), collected around each original link, have the
hypotheses of the companion odd differential lemma. The linear-row
Gram matrix is bounded on the complete row-index space, rather than
entrywise and then summed: the complete one-particle row transformation
has operator norm at most `sqrt(128)` and the original site/link
incidence has fixed degree. The fixed Clifford contractions add a
constant independent of `V`.

The differential lemma, applied to both adjoint orders, gives on the
smooth full gauge/Fock domain

\[
 \sum_\alpha\left(\|Q_\alpha^E u\|^2+
                  \|(Q_\alpha^E)^\dagger u\|^2\right)
 \le\frac C{\beta^2}
 \left(\sum_{e,k}\|L_e^k u\|^2+V\|u\|^2\right).
\tag{3}
\]

The finite constant in (3) is the one obtained by summing the explicit
exponential coefficient bounds of the two companion lemmas. In
particular it is independent of mass, gauge field, spatial period and
beta on the entire original mass cap. Its numerical size is not used
to claim a finite onset for an asymptotic statement.

In the proof of (3), the principal second derivative coefficient is
the full scalar anticommutator of two dressed linear rows. The
first-order terms include every derivative of those rows and the
same-link Lie brackets. The zero-order contacts remain odd; their
anticommutators vanish for disjoint canonical supports and their
exponential tails sum absolutely. This gives `V` on the right side
of the squared estimate. A triangle bound on the sum of local rows
would give `V^2` instead.

## 2. Thermal columns on the forest mass interval

Use the same original interval as the forest input,

\[
 \max\left(-\frac1{2592},-\frac3{25\log N}\right)
 \le m\le\frac1{2592},\qquad
 \beta=4\log N,\quad3\mid N,\quad N\ge36.
\tag{4}
\]

The bounds below hold uniformly at all sufficiently large admitted
cutoffs, with no numerical threshold asserted. Apply the inherited
polar and kinetic-Casimir proof separately to each original left
generator, and also to each right generator when its frame is used.
Its normalized density derivative has the same local bound, and
its squared kinetic norm is bounded by its own one-link Casimir.
Thus the proof gives the following estimate for each individual
generator `D`; this is not inferred from a bound on the sum of
an outgoing and an incoming generator:

\[
 \|MDM^{-1}\rho^{1/2}\|_2\le C(1+\beta).
\tag{5}
\]

Since `MDM^{-1}=D-(DM)M^{-1}`, the same locality theorem and the four
spatial plaquette incidences give

\[
 \|(DM)M^{-1}\|\le C(1+\beta),\qquad
 \sum_{e,k}\|L_e^k\rho^{1/2}\|_2^2\le CV(1+\beta)^2.
\tag{6}
\]

The gauge scalar half-density contribution in the first bound of
(6) is bounded by the original local spatial Wilson force.
The fermionic scalar is retained as well: the exact determinant
normalization of `F_m^{can}` gives its normalized Fock trace as
`tr(B_m^{-1} D B_m)/4`. The derivative of `B_m` has rank at most
twelve and norm at most four, and `||B_m^{-1}||<=2`; hence this
scalar has absolute value at most twenty-four. The remaining
fermionic contribution has a trace-class one-particle coefficient
anchored at the differentiated link, so its quadratic Fock norm
is uniformly bounded. Neither contribution costs the number of
Fock states.

For each original local witness `g=I,f,A_alpha,fA_alpha`, its norm is
bounded and the squared sum of its original link-derivative norms is
bounded. The finite polynomial factors and the complete Gaussian
rows satisfy these statements by the same anchored estimates.
The ordinary product rule therefore yields

\[
 \sum_{e,k}\|L_e^k g\rho^{1/2}\|_2^2\le CV(1+\beta)^2.
\tag{7}
\]

Apply (3) column by column and sum with the original positive thermal
weights. Because beta is at least four, (7) proves

\[
 \boxed{\displaystyle
 \sum_\alpha\left(\|Q_\alpha^E g\rho^{1/2}\|_2^2+
       \|(Q_\alpha^E)^\dagger g\rho^{1/2}\|_2^2\right)\le CV.}
\tag{8}
\]

Every inverse and similarity used here is the original finite
one-particle/canonical map, and each thermal input is physical.
The full kinematic output is summed before the gauge-invariant
current is contracted. Equation (8) improves the squared `CV^2`
bound obtained by the earlier triangle sum.

## 3. The required graph estimate also improves

An improved thermal norm alone does not settle the term in which
both witness columns are omitted. We prove its graph estimate
separately. In the kinetic presentation use the inherited
`H=log(lambda_0^{3V}/K)` and `Y=log(C_T/S)` of the transfer proof.
Its form calculation gives

\[
 \|(1+H)u\|\le C\|(1+Y)u\|.
\tag{9}
\]

All one-link energy summands of `H` are nonnegative and commute.
The exact Bessel recurrence bound `n_e<=beta+4h_e`, with the original
Casimir `n_e(n_e+2)/4`, consequently implies

\[
 \sum_{e,k}\|L_e^k u\|^2
 \le C\left(\beta^2V\|u\|^2+\|(1+H)u\|^2\right).
\tag{10}
\]

Here `sum h_e^2<=H^2` holds as an operator identity on the common
commuting spectral representation. Both endpoint directions have
the same bound.

For the conjugated derivative use the exact polar identity and
Schur multiplier of the input:

\[
 UMDM^{-1}U^\dagger=S^{1/2}DS^{-1/2},
\]

\[
 (S^{1/2}DS^{-1/2}-D)_{rs}
 =-\frac{\sqrt{\lambda_r}}{\sqrt{\lambda_r}+\sqrt{\lambda_s}}
       (S^{-1/2}[D,S]S^{-1/2})_{rs}.
\tag{11}
\]

Each last normalized commutator has norm at most `C(1+beta)`.
On one unit input interval of `Y`, the geometric expansion written
in the input proof bounds this Schur multiplier on all output
eigenvalues by a fixed constant. The same proof acts on the direct
sum over the original links: its bound is `C sqrt(V)(1+beta)`.
Summing the unit input intervals by Cauchy–Schwarz with weights
`(1+j)^{-2}` gives

\[
 \left(\sum_{e,k}\|
 (S^{1/2}L_e^kS^{-1/2}-L_e^k)u\|^2\right)^{1/2}
 \le C\sqrt V(1+\beta)\|(1+Y)u\|.
\tag{12}
\]

This is a statement about the whole direct-sum norm. It follows
from the uniform interval bound and the convergent sum of those
weights, and does not assert an unrestricted operator norm for
the individual Schur multiplier.

Combine (9)–(12) with the complete local coefficient connection
in (6), conjugating the entire vector and transfer by the same
polar unitary. Apply (3). In the potential-centered notation again,

\[
 \boxed{\displaystyle
 \sum_\alpha\left(\|Q_\alpha^E u\|^2+
             \|(Q_\alpha^E)^\dagger u\|^2\right)
 \le CV\|(1+Y)u\|^2.}
\tag{13}
\]

In particular the bilinear graph bound has `C sqrt(V)` rather
than `CV`. Domain passage is by the original smooth finite
eigenvalue sums and their convergent full forms. No spectral
state is discarded from a physical expectation.

## 4. Unequal windows matched to the two original arcs

This section uses only (8), (13) and the inherited local witness,
its inverse moment, and its two-arc comparison. The magnetic
operator already has norm at most `C sqrt(V)`. The local witness
for the complete `Q_alpha^E+Q_alpha^B` has magnitude at least
`c beta^{-3}`.

For a local test, removing outputs farther than `J` in either
direction from its input energy has ordinary thermal norm at
most `C exp(-J/2)` and first-graph norm at most
`CV exp(-J/2)`. These are the original forest tail estimates;
they are not improved here.

In the first witness term, the left test is `A_alpha` and the
right test is `f`. Use potentially different widths `J_1,J_2`.
The exact subtraction has its two single-tail terms and one
double-tail term. Equations (8), (13), and thermal
Cauchy–Schwarz bound the error by

\[
 C\sqrt V\left(e^{-J_1/2}+e^{-J_2/2}\right)
 +CV^{3/2}e^{-(J_1+J_2)/2}.
\tag{14}
\]

Both adjoint orders are covered. In the second witness term only
the bra `fA_alpha` is cut, and the bound is
`C sqrt(V) exp(-J_3/2)`.

At the original `t=N/3`, put the longer interval on the output
carrying the shorter thermal exponent. Choose exactly

\[
 \begin{aligned}
 J_1&=\lceil6\log N+12\log\beta\rceil,\\
 J_2&=\lceil3\log N+12\log\beta\rceil,\\
 J_3&=\lceil3\log N+12\log\beta\rceil.
 \end{aligned}
\tag{15}
\]

Since `V=N^3`, (14) is bounded by
`C beta^{-6}+C beta^{-12}`. The second witness error is
bounded by `C beta^{-6}`. Dividing these exact upper bounds by
the witness scale `beta^{-3}` tends to zero.

For completeness the retained first term is compared to the
original source norm entry by entry. If the input energy belongs
to the unit interval beginning at `b`, the two retained output
energies are at most `b+J_1+1` and `b+J_2+1`. Thus

\[
 \frac{\lambda_r^t\lambda_u^{N-t}}{Z_N}
 \ge\frac{C_T^N e^{-bN}}{Z_N}
       e^{-t(J_1+1)-(N-t)(J_2+1)}.
\tag{16}
\]

The bounded local tests and the same Hilbert–Schmidt
Cauchy–Schwarz argument of the input proof therefore apply to
the rectangular, unequal intervals. Each entry occurs for at
most `2 min(J_1,J_2)+2` input intervals. For the second witness
term the input is unchanged, so its direct squared weight
comparison costs at most `exp(t(J_3+1))`. All multiplicities and
witness factors outside these exponentials have logarithm
bounded by a constant times `log N+log beta`.

The largest exponential cost from (15)–(16), divided by
`N log N`, tends to exactly

\[
 \frac13\,6+\frac23\,3=4;
 \qquad \frac13\,3=1\quad\hbox{for the second term}.
\tag{17}
\]

Both thermal placements are retained by the original four-row
adjoint relation. Consequently, uniformly in the mass interval
(4), the complete original current satisfies

\[
 \boxed{\displaystyle
 \limsup_{\substack{N\to\infty\\3\mid N}}
 \sup_m\frac{-\log c_2(N/3)}{N\log N}\le4.}
\tag{18}
\]

Equation (18) retains the full electric–magnetic interference.
Only the complete fixed mixture is asserted here. No stronger
uniform rate for every complex electric–magnetic direction is
inferred without checking its small-electric-coefficient case.

## 5. The whole original signed mass cap

The coefficient estimate (3) and graph estimate (13) hold on the
whole original cap `|m|<=1/2592`. Only the vacuum input used in
(5)–(8) changes outside the forest interval. The full-cap input
gives the per-link kinetic derivative bound `C(beta+sqrt(V))`.
The same normalized density connection, polar formula, and
product rule with a local test therefore give

\[
 \sum_\alpha\left(\|Q_\alpha^E g\rho^{1/2}\|_2^2+
       \|(Q_\alpha^E)^\dagger g\rho^{1/2}\|_2^2\right)
 \le CV\left(1+\frac V{\beta^2}\right).
\tag{19}
\]

For the original local tests of link degree four, the inherited
full-cap ordinary and first-graph omitted norms are respectively
`CV^{3/2} exp(-J/2)` and `CV^{5/2} exp(-J/2)`. The degree-eight
test `fA_alpha` has ordinary omitted norm
`CV^{7/2} exp(-J/2)`. Thus at sufficiently large cutoffs the
single-tail and double-tail errors in the first witness term
are bounded, respectively, by

\[
 C\frac{V^{5/2}}\beta(e^{-J_1/2}+e^{-J_2/2}),\qquad
 CV^{9/2}e^{-(J_1+J_2)/2}.
\tag{20}
\]

The second witness error is bounded by
`CV^{9/2} beta^{-1} exp(-J_3/2)`. In these bounds the magnetic
norm costs only `sqrt(V)` and is absorbed. Choose

\[
 J_1=J_2=\lceil15\log N+12\log\beta\rceil,
 \qquad J_3=\lceil27\log N+12\log\beta\rceil.
\tag{21}
\]

The single-tail bounds are at most `C beta^{-7}`; the double-tail
bound is at most `C N^{-3/2} beta^{-12}`. Their ratio to the
original witness scale `beta^{-3}` tends to zero. The same exact
weight comparison (16) costs rate fifteen for the first term
and rate nine for the second. Consequently

\[
 \boxed{\displaystyle
 \limsup_{\substack{N\to\infty\\3\mid N}}
 \sup_{|m|\le1/2592}
 \frac{-\log c_2(N/3)}{N\log N}\le15.}
\tag{22}
\]

This complete-current statement does not use a positive raw
many-time Pfaffian measure. It uses the original positive
transfer norm and all four original spinor outputs.

## 6. Consequences for complete signed errors

The original forest center-area tail has rate `-7L/2` for every
fixed-degree cofactor. The companion inventory verifies its
hypotheses for the entire force/current bracket, with both
degree-two and degree-four sources. Combining it with (18)
gives the one-history, same-current omitted-error rate

\[
 4-\frac{7L}{2}.
\tag{23}
\]

Thus retaining all original center configurations with total
disagreement at most `2N` gives rate at most `-3`. All retained
continuous adjoint fields, flat center lifts, original sources
and original Wilson weights are still integrated.

For the original two independent-history numerator and determinant,
the input forest theorem and telescoping of their complete signed
products preserve the absolute rate `-7L/2`. Dividing their error
by the original `c_2(N/3)^2` costs at most eight. Consequently
retaining total disagreement at most `3N` in each history gives

\[
 8-\frac72\,3=-\frac52.
\tag{24}
\]

Own signed-vacuum normalization preserves these rates by the
same original vacuum comparison. These are actual integrated
error bounds. The retained signed numerator and determinant
still require evaluation or a sign argument. Equations
(18), (22)–(24) supply neither an admissible tuned mass nor the
condition `N mathfrak m_N ->0`. The unchanged B08.3 acceptance
therefore awards no new completion points to this theorem.
