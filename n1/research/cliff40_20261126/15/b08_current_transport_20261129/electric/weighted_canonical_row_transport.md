# Exact weighted canonical-row corrections and the actual clover coefficient

29 November 2026, Asia/Shanghai. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, /root/electric_estimate.
Task `cliff40-15`, Issue 149, PR 166; original Wilson--Majorana B08.3.
Immutable input: `5adae318448dc7b80b2eb4d7273e38c138725f3f`.

The companion canonical-row inequality was proposed and derived by
/root/temporal_mass. Sections 1--2 independently check its
weighted kinetic interface. Sections 3--5 derive a separate
obstruction for the actual complete magnetic clover coefficient:
its quadratic-row transport has no universal bound from only the
first kinetic logarithm, even on the full original physical space.
This is not a counterexample for the actual thermal-current column.

## 1. The six exact kinetic correction terms

Use the original kinetic-centered transfer and complete slice density,

\[
T=K^{1/2}vF_m^{\mathrm{can}}K^{1/2},
\qquad |m|\le\frac1{2592},\qquad \beta>0.
\tag{1}
\]

As in the companion theorem, h(U) is any smooth bosonic row on
all original canonical annihilators. Keep h(U)c in its original
coherent order, with the complete source spinor output retained.
The row coefficients commute pointwise with the full Fock density.
The exact original CAR contact is the complete expression

\[
(h(U)c)^\dagger (h(U)c)-(h(U)c) (h(U)c)^\dagger.
\tag{2}
\]

Expand each first or last kinetic factor once, retaining its order.
The exact difference between the transfer expression and the
congruence of its complete pointwise expression is

\[
\begin{aligned}
&(h(U)c)^\dagger T (h(U)c)-(h(U)c) T (h(U)c)^\dagger-\frac12\{\bigl((h(U)c)^\dagger(h(U)c)-(h(U)c)(h(U)c)^\dagger\bigr),T\}\\
&\quad-K^{1/2}
\left[
(h(U)c)^\dagger vF_m^{\mathrm{can}}(h(U)c)
-(h(U)c) vF_m^{\mathrm{can}}(h(U)c)^\dagger
-\frac12\{\bigl((h(U)c)^\dagger(h(U)c)-(h(U)c)(h(U)c)^\dagger\bigr),vF_m^{\mathrm{can}}\}
\right]K^{1/2}\\
={}&[(h(U)c)^\dagger,K^{1/2}]vF_m^{\mathrm{can}}K^{1/2}(h(U)c)
+K^{1/2}(h(U)c)^\dagger vF_m^{\mathrm{can}}[K^{1/2},(h(U)c)]\\
&-[(h(U)c),K^{1/2}]vF_m^{\mathrm{can}}K^{1/2}(h(U)c)^\dagger
-K^{1/2}(h(U)c) vF_m^{\mathrm{can}}[K^{1/2},(h(U)c)^\dagger]\\
&-\frac12[\bigl((h(U)c)^\dagger(h(U)c)-(h(U)c)(h(U)c)^\dagger\bigr),K^{1/2}]vF_m^{\mathrm{can}}K^{1/2}
-\frac12K^{1/2}vF_m^{\mathrm{can}}[K^{1/2},\bigl((h(U)c)^\dagger(h(U)c)-(h(U)c)(h(U)c)^\dagger\bigr)].
\end{aligned}
\tag{3}
\]

No division by the transfer occurs in (3). All original canonical
modes, creators, annihilators and the scalar CAR contact occur.
The six right-hand terms vanish for a constant bosonic row because
all canonical fermion operators commute with K. They do not vanish
for a general gauge-dependent row.

For completeness, the pointwise identity in the companion theorem
has the exact contact

\[
\begin{aligned}
&(h(U)c)^\dagger F_m^{\mathrm{can}}(h(U)c)-(h(U)c) F_m^{\mathrm{can}}(h(U)c)^\dagger
-\frac12\{\bigl((h(U)c)^\dagger(h(U)c)-(h(U)c)(h(U)c)^\dagger\bigr),F_m^{\mathrm{can}}\}\\
&=[F_m^{\mathrm{can}},(h(U)c)]^\dagger
(F_m^{\mathrm{can}})^{-1}
[F_m^{\mathrm{can}},(h(U)c)]
+h(U)(I-B_m^{-1})h(U)^\dagger F_m^{\mathrm{can}}.
\end{aligned}
\tag{4}
\]

Indeed the complete Gaussian CAR identity is

\[
\{(h(U)c),F_m^{\mathrm{can}}(h(U)c)^\dagger(F_m^{\mathrm{can}})^{-1}\}
=h(U)B_m^{-1}h(U)^\dagger I.
\tag{5}
\]

The bottom-right block of the full canonical conjugation matrix
is `B_m^{-T}`; equivalently (5) is the upper-left block
`B_m^{-1}` of the inverse matrix in [1, equations (13)--(16)].
The pairing part contributes annihilators to the transformed
creator and therefore no extra scalar CAR contact. Expanding the
commutator square in (4) proves the equality without a physical
Dirac inverse. The full positive slice inverse is the only inverse
in (4).

## 2. Exact density-weighted quadratic-form placement

For any smooth complete input vector f, the quadratic form of
the right-hand side of (3) is exactly

\[
\begin{aligned}
&2\operatorname{Re}
\left\langle
(vF_m^{\mathrm{can}})^{1/2}(h(U)c)K^{1/2}f,\,
(vF_m^{\mathrm{can}})^{1/2}[K^{1/2},(h(U)c)]f
\right\rangle\\
&\quad+\left\|(vF_m^{\mathrm{can}})^{1/2}[K^{1/2},(h(U)c)]f\right\|^2\\
&+2\operatorname{Re}
\left\langle
(vF_m^{\mathrm{can}})^{1/2}(h(U)c)^\dagger K^{1/2}f,\,
(vF_m^{\mathrm{can}})^{1/2}[K^{1/2},(h(U)c)]^\dagger f
\right\rangle\\
&\quad-\left\|(vF_m^{\mathrm{can}})^{1/2}[K^{1/2},(h(U)c)]^\dagger f\right\|^2\\
&-\operatorname{Re}
\left\langle
(vF_m^{\mathrm{can}})^{1/2}[K^{1/2},\bigl((h(U)c)^\dagger(h(U)c)-(h(U)c)(h(U)c)^\dagger\bigr)]f,\,
(vF_m^{\mathrm{can}})^{1/2}K^{1/2}f
\right\rangle .
\end{aligned}
\tag{6}
\]

In particular the creator commutator norm has the displayed negative
sign. This expression follows by expanding
`K^(1/2)(h(U)c)=(h(U)c)K^(1/2)+[K^(1/2),h(U)c]` and
`K^(1/2)(h(U)c)^dagger=(h(U)c)^dagger K^(1/2)-[K^(1/2),h(U)c]^dagger`
inside the two squared norms. The last term comes from the full
anticommutator with the complete quadratic contact in (2). It is not an extra scalar contact.

On the common domain of these complete compositions,

\[
\begin{aligned}
&\left\|(vF_m^{\mathrm{can}})^{1/2}[K^{1/2},(h(U)c)]f\right\|^2\\
&=\left\|
T^{1/2}(K^{-1/2}(h(U)c)K^{1/2}-(h(U)c))f
\right\|^2,\\
&\left\|(vF_m^{\mathrm{can}})^{1/2}[K^{1/2},(h(U)c)]^\dagger f\right\|^2\\
&=\left\|
T^{1/2}(K^{-1/2}(h(U)c)^\dagger K^{1/2}-(h(U)c)^\dagger)f
\right\|^2,\\
&\left\|(vF_m^{\mathrm{can}})^{1/2}[K^{1/2},\bigl((h(U)c)^\dagger(h(U)c)-(h(U)c)(h(U)c)^\dagger\bigr)]f\right\|^2\\
&=\left\|
T^{1/2}(K^{-1/2}\bigl((h(U)c)^\dagger(h(U)c)-(h(U)c)(h(U)c)^\dagger\bigr)K^{1/2}-\bigl((h(U)c)^\dagger(h(U)c)-(h(U)c)(h(U)c)^\dagger\bigr))f
\right\|^2.
\end{aligned}
\tag{7}
\]

These are squared-form identities using
`T=K^(1/2)vF_m^can K^(1/2)`, rather than commutations of T
with a multiplier. Both conjugated source orders in (7) are retained.

The inherited fundamental-link estimate acts on a specified complete
current column. It does not remove the left `T^(1/2)` in (7),
replace f by that column without accounting for its thermal powers,
or control the complete quadratic coefficient in (2). Extracting
`||T||^(1/2)` alone leaves a different column norm and supplies
no bound for its ratio to the original signal.

## 3. The actual complete magnetic coefficient is not constant

Now use the actual spatially summed magnetic current, with all
three magnetic planes and all four original spinor outputs. Pair
each of its two original canonical annihilation rows with its
original creation row. The source dictionary [1, equation (8)]
gives rows h(U)c and their complete creator orders,
with the physical canonical-field normalization unchanged.
In this section the sum of the complete contact in (2) runs over
the two original annihilation rows, each paired with its original
creator.
It is precisely the magnetic annihilation-family quadratic
coefficient that occurs when the canonical annihilation-row
inequality is applied once to each such pair. Every spatial site,
magnetic plane and color occurs in both rows.
Each h(U) in the coherent-pair sum is the original row belonging
to that pair.

This sum does not add a second contact for the adjoint of each
row: its contact is the negative of the displayed annihilation
contact, so that doubled unweighted sum would vanish. The coefficient tested below is the one in the stated
annihilation-family application, not an asserted nonzero sum over
an adjoint-closed Majorana family.

Let `|0>` be the original canonical empty Fock vector. It is a
test vector in the complete original Fock space, not a changed
occupation space or a transfer ground state. The canonical CAR,
including all spatial modes in the original summed current, gives

\[
\boxed{
\left(\sum_{\text{original coherent pairs}}\bigl((h(U)c)^\dagger(h(U)c)-(h(U)c)(h(U)c)^\dagger\bigr)\right)|0\rangle
=
4\sum_x\sum_{1\le i<j\le3}
\operatorname{tr}_{2}\bigl(F_{ij}(x)^2\bigr)|0\rangle.
}
\tag{8}
\]

Here is the normalization. The original magnetic Clifford factors
are the complete `gamma_i gamma_j`. Their full four-output
trace is four times the plane Kronecker delta. Counting each
annihilation/creation pair once gives twice that delta. The color
normalization is
`sum_j (F_ij^j)^2=-2 tr_2(F_ij^2)`. Thus the sum of squared
annihilation-row coefficients is
`-4 sum_(x,i<j) tr_2(F_ij^2)`.
The (h(U)c)^dagger(h(U)c) part annihilates the empty vector,
while the (h(U)c)(h(U)c)^dagger contact gives precisely this full coefficient
square. Cross-site terms cancel by the complete canonical CAR;
cross-plane terms cancel by the complete Clifford trace. Both
cancellations are performed before (8).

Every clover in (8) is the original four-leaf clover

\[
F_{ij}(x)=\frac18
\sum_{q\in\mathrm{clover}_{ij}(x)}(U_q-U_q^{-1}).
\tag{9}
\]

Fix any one original elementary spatial plaquette p. The terms
quadratic in that same leaf, in the complete sum in (8), contribute

\[
4\cdot\frac1{64}
\operatorname{tr}_{2}\bigl((U_p-U_p^{-1})^2\bigr)
=\frac18\left[(\operatorname{tr}_2U_p)^2-4\right]
\tag{10}
\]

per clover containing p. Each original plaquette occurs in exactly
four such based clovers. Its complete diagonal contribution is
therefore

\[
\frac12\left[(\operatorname{tr}_2U_p)^2-4\right]
=\frac12\bigl(\chi_1(U_p)-3\bigr).
\tag{11}
\]

The spin-one character in (11) is the existing SU(2) character
`chi_1(U)=(tr_2 U)^2-1`. Equation (11) includes all four
corners, not an isolated retained leaf.

## 4. All cross-leaf terms in the complete physical matrix element

Use the complete gauge-invariant character function
`chi_(n/2)(U_p)`, with the original canonical empty Fock
vector, as a test vector. It has norm one under the normalized
full product Haar measure. All links outside p retain their full
Haar integration.

For `N>=36`, distinct elementary plaquettes share at most one
unoriented link. A cross term from two distinct leaves therefore
has a link outside p that occurs in only one of those leaves.
Its fundamental matrix entry has zero Haar integral. This proves
that every cross-leaf term in the complete sum in (8) has zero
matrix element between the two test functions on p. The argument
also covers a cross term where neither leaf is p: the symmetric
difference of their two four-link supports contains at least six
links, whereas p has only four.

A diagonal term belonging to a different plaquette has only its
constant part after the outside links are integrated. That part
has zero matrix element between distinct characters on p.
Cross-site and cross-plane contributions were already handled
by the complete CAR and spinor trace in (8). Thus none has been
discarded by assumption.

The complete SU(2) character product, for every `n>=2`, is

\[
\chi_1\chi_{n/2}
=\chi_{(n+2)/2}+\chi_{n/2}+\chi_{(n-2)/2}.
\tag{12}
\]

All three allowed terms occur. Equations (8)--(12) and Haar
orthogonality give the exact complete-source matrix element

\[
\boxed{
\left\langle
\chi_{(n+2)/2}(U_p)|0\rangle,\,
\left(\sum_{\text{original coherent pairs}}\bigl((h(U)c)^\dagger(h(U)c)-(h(U)c)(h(U)c)^\dagger\bigr)\right)
\chi_{n/2}(U_p)|0\rangle
\right\rangle
=\frac12 .
}
\tag{13}
\]

These test vectors are in the original physical space: the loop
character and the canonical empty vector are both invariant under
every original site gauge transformation. They are not a replacement
for the physical thermal state or for the full current.

## 5. Exact failure of a universal first-logarithm transport bound

The original product convolution K acts on the complete loop
character by

\[
K\bigl[\chi_{n/2}(U_p)|0\rangle\bigr]
=\lambda_n^4\lambda_0^{3N^3-4}
\chi_{n/2}(U_p)|0\rangle,
\qquad
\lambda_n=\frac{2e^{-\beta}}{\beta}I_{n+1}(\beta).
\tag{14}
\]

Each of the four loop links carries its full representation n;
all other link factors have their constant eigenvalue lambda_0.
Consequently (13) gives

\[
\begin{aligned}
&\left\langle
\chi_{(n+2)/2}(U_p)|0\rangle,\,
\left[
K^{-1/2}
\left(\sum_{\text{original coherent pairs}}\bigl((h(U)c)^\dagger(h(U)c)-(h(U)c)(h(U)c)^\dagger\bigr)\right)
K^{1/2}
-\sum_{\text{original coherent pairs}}\bigl((h(U)c)^\dagger(h(U)c)-(h(U)c)(h(U)c)^\dagger\bigr)
\right]
\chi_{n/2}(U_p)|0\rangle
\right\rangle\\
&=\frac12\left[
\left(\frac{\lambda_n}{\lambda_{n+2}}\right)^2-1
\right].
\end{aligned}
\tag{15}
\]

The spectator factor
`lambda_0^((3N^3-4)/2)` cancels exactly between the two kinetic
half-powers. The full first kinetic logarithm in the same input
test vector is exactly

\[
\left\langle
\chi_{n/2}(U_p)|0\rangle,\,
\left[-\log\frac K{\lambda_0^{3N^3}}\right]
\chi_{n/2}(U_p)|0\rangle
\right\rangle
=4\log\frac{\lambda_0}{\lambda_n}.
\tag{16}
\]

Every vector used here is a finite character polynomial and the
complete quadratic magnetic coefficient is a finite link
polynomial. Their compositions therefore lie in the original
common polynomial domain of both kinetic half-powers. No inverse
is applied outside its domain and no representation family is
removed from the model.

The positive Bessel recurrence in [2, equations (6)--(7)] implies

\[
\frac{\lambda_n}{\lambda_{n+2}}
\ge\frac{4(n+2)(n+3)}{\beta^2}.
\tag{17}
\]

For every integer `n>=max{2,beta}`, (15) and the norm-one output
test vector therefore give

\[
\boxed{\begin{aligned}
&\left\|
\left[
K^{-1/2}
\left(\sum_{\text{original coherent pairs}}\bigl((h(U)c)^\dagger(h(U)c)-(h(U)c)(h(U)c)^\dagger\bigr)\right)
K^{1/2}
-\sum_{\text{original coherent pairs}}\bigl((h(U)c)^\dagger(h(U)c)-(h(U)c)(h(U)c)^\dagger\bigr)
\right]
\chi_{n/2}(U_p)|0\rangle
\right\|^2\\
&\qquad\ge
\frac14\left[
\left(\frac{\lambda_n}{\lambda_{n+2}}\right)^2-1
\right]^2
\ge\frac{16(n+2)^4(n+3)^4}{\beta^8}.
\end{aligned}}
\tag{18}
\]

On the other hand, the leading positive term in the full Bessel
series and `(n+1)!<=(n+1)^(n+1)` give

\[
0\le\log\frac{\lambda_0}{\lambda_n}
\le\log I_1(\beta)
+(n+1)\log\frac{2(n+1)}{\beta}.
\tag{19}
\]

At every fixed original positive beta, (18)--(19) prove that the
ratio of the squared transport norm in (18) to
`1+4 log(lambda_0/lambda_n)` is unbounded over the complete
representation sequence.

This also yields norm-one complete physical test vectors with
first kinetic logarithmic expectation at most one and unbounded
squared transport norm: combine the constant gauge function with
the n-th loop character, both tensored with the original empty
vector, using squared weights

\[
\frac{4\log(\lambda_0/\lambda_n)}
{1+4\log(\lambda_0/\lambda_n)},
\qquad
\frac1{1+4\log(\lambda_0/\lambda_n)}.
\tag{20}
\]

For `n>=2`, the constant input cannot contribute to the
`(n+2)/2` output character in (15): every link in the complete
quadratic clover coefficient has degree at most two. Its matrix
element is therefore zero. The nonzero contribution in (15) is
multiplied only by the square root of the second weight in (20).
Equations (18)--(19) still make its squared norm unbounded.
The test is an ordinary vector calculation in the complete
physical space and retains the full operator.

## 6. Consequences for the actual weighted-row question

The actual magnetic annihilation-family application does contain
the quadratic transport in (15), with its nonzero normalization (13).
Their four-leaf structure and complete spinor/color sums do not
remove it. The first logarithmic moment established in [3] is
therefore insufficient as a universal form-bound argument for
this coefficient. A suitable higher moment, a weighted estimate
for the actual thermal columns in (6)--(7), or a proved cancellation
with the other complete source terms is still required.

This is a logical boundary for applying the existing estimate.
It does not show that the actual current-bearing state has large
high-representation weight. It also does not rule out cancellation
among the full six correction terms in (3), among opposite
coherent-family contacts, or in the complete electric/magnetic
Ward readouts. In particular no failure of an actual-current
thermal bound has been proved.

The full electric clover has not been treated as a multiplication
row. Its exact original one-density primitives remain [4,
equations (14)--(15)]

\[
\begin{aligned}
\frac1\beta\sum_j\{D_i^j,c^jT\},
\qquad
\frac1\beta\sum_j\{D_i^j,Tc^{j\dagger}\},
\end{aligned}
\tag{21}
\]

with the original incoming/outgoing derivative
`D_i^j=L_(x,i)^j+R_(x-e_i,i)^j`, both coherent orders and
their full adjacent transfer factors. In a two-strip thermal trace
their unchanged powers are
`T^(N-u-1)` and `T^(u-1)`, as in [4].
Neither (4) nor the magnetic coefficient calculation replaces
(21) by a smooth single-slice row.

No physical endpoint sign, tuned mass, original scaled mass limit,
or scientific score increment follows from this note.

## Sources, attribution and exact checks

The companion identity and the original six-term correction
expansion were supplied by /root/temporal_mass. Their independent
algebraic verification and the form placement are recorded here.
The actual complete clover contact calculation (8)--(20) is by
the author of this note. Root and the acceptance reviewer may
independently review its frozen statement.

The exact input sources, fetched and checked byte for byte at the
immutable input commit, are recorded separately in
`weighted_source_registry.json`.

1. `b08_actual_admissibility_20261128/relative/sources/source_transfer_theorem.md`,
   equations (3), (8), (13)--(16): full Fock density, source map
   and complete canonical conjugation.
2. `b08_actual_admissibility_20261128/relative/weighted_wilson_source_transport.md`,
   equations (6)--(15): complete Wilson eigenvalues, both coupling
   directions and all spatial clover leaves.
3. `b08_complete_current_energy_20261128/current/complete_adjoint_bilinear_and_score.md`,
   equations (3)--(5): actual complete-current first logarithmic
   moment and its scope.
4. `b08_running_domain/response/polynomial_full_current_response.md`,
   equations (14)--(15): both actual electric primitive orders and
   complete original thermal padding.
5. `b08_actual_admissibility_20261128/relative/sources/current_and_ward.md`,
   equations (3)--(5): original canonical field normalization,
   four-leaf curvature and full Clifford source.

The exact checker verifies the six correction terms and weighted
form identities on a full auxiliary gauge/Fock tensor space,
then checks the complete coherent contact, all clover corner
counts at the original period 36, the cross-leaf support rule and
the exact rational constants. This is not an interacting
`N=36` integral or a regulator restriction. The infinite
representation conclusion follows from (17)--(19), not from a
finite list of representation tests.

**Signed:** ChatGPT, GPT-6 Astra Pro, /root/electric_estimate.
