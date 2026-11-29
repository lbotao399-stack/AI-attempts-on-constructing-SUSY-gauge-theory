# Signed local Haar tensors for the complete fine-block source polynomial

## Scope and immutable input

This packet continues PR #228, head
`0325a3c896573496f97788d120467392999c42d0`, tree
`7316761eaf74b0723634029ecf7c207e1050cf95`. Its inputs are the exact
fine-Pfaffian theorem and Section 5 of `remaining_gauge_cubature.md` in
that packet. It does not use the direct-Ward branch.

The result below is an exact structured integration rule, together with
an evaluated one-link, complete twelve-fermion-coordinate method check.
The physical six readouts, their thirteen Haar bilinears, and their
original gauge-integrated centers have not thereby been evaluated.
The fixture is expressly separate from the original separated cut.
Its four assigned clover boundary labels are not the original thermal
sites. No original acceptance claim follows from its nonzero entries.

The original requirements remain

\[
3\mid N,\quad N\ge36,\quad t=N/3,\quad |m|\le1/2592,
\quad\beta_N=4\log N,
\]

\[
\widehat\delta_N(m_N)\ne0,
\qquad N\left|P_N(m_N)/\widehat\delta_N(m_N)\right|\longrightarrow0.
\]

Every physical product still has its two independent gauge and thermal
histories. Each auxiliary single-gauge Haar bilinear has two complete
fermion copies. Sharing that auxiliary gauge variable does not identify
the two physical histories.

## 1. Exact local contraction before absolute values

Use the inherited unit-quaternion coordinates

\[
U=q_0I+i\sum_{a=1}^3q_a\sigma_a,
\qquad q_0^2+q_1^2+q_2^2+q_3^2=1.
\]

Retain the full signed coefficient of every monomial of each original
Berezin polynomial. For one link, multiply all incident factors, including
both complete fermion copies, before applying the following linear
functional:

\[
\int dU\prod_{a=0}^3q_a^{2n_a}
=\frac{\prod_{a=0}^3(2n_a)!}
 {4^{\sum_an_a}\prod_an_a!\,(\sum_an_a+1)!},
\qquad
\int dU\prod_{a=0}^3q_a^{r_a}=0
\quad\text{if any }r_a\text{ is odd}.
\tag{1}
\]

For example the nonzero moments obey the exact recursion

\[
\int q_a^{2n_a}\prod_{b\ne a}q_b^{2n_b}\,dU
=\frac{2n_a-1}{2(\sum_bn_b+1)}
\int q_a^{2n_a-2}\prod_{b\ne a}q_b^{2n_b}\,dU.
\tag{2}
\]

The base moment is one. Reflection of one quaternion coordinate proves
the odd rule. The spherical Gaussian integral, divided by its radial
integral, gives (1); (2) then follows by cancellation of factorials.
All coefficients may remain complex. The adjoint in a bilinear conjugates
these coefficients; it leaves the real quaternion variables unchanged.

The exact identity

\[
q_0^2=1-q_1^2-q_2^2-q_3^2
\tag{3}
\]

can be used at every intermediate multiplication. Polynomial division
by the monic left side minus the right side produces the same function
on every SU(2) link, including every retained singular chart. It removes
no physical field or source. There is no rational retained inverse.

For each original hatted readout the inherited one-link degree is at
most thirteen. Its exact remainder in (3) has at most

\[
\binom{16}{3}+\binom{15}{3}=560+455=1015
\tag{4}
\]

monomials: the first term has exponent zero of \(q_0\), the second
exponent one. A product of two such remainders has exponent of \(q_0\)
at most two. Its nonzero Haar moments use only exponents zero or two
of \(q_0\), and even exponents of the other three coordinates. Their
number is again at most

\[
\binom{16}{3}+\binom{15}{3}=1015.
\tag{5}
\]

Equation (5) counts the direct product of the two separately reduced
polynomials, as in a shared bilinear moment matrix. If (3) is applied
once more to the combined product, its exponent of \(q_0\) is again at
most one. The nonzero moments then have no \(q_0\) factor, so only
\(\binom{16}{3}=560\) moment slots are sufficient. Neither upper bound
is asserted to be minimal. The executed tensor calculation below uses
the direct bilinear moment matrix and records its actual counts.

These counts concern the thirteen **unweighted** Haar bilinears only.
Inserting arbitrary gauge-weight polynomials or characters changes
the degree count. It is not a cost bound for the interacting lattice.

A complete contraction algorithm is now fixed. Begin with the original
Wilson hopping, mass, source, curvature and contact factors for both
copies. Choose an ordering of the gauge links. At each link combine all
incident signed factors, retaining their remaining gauge, fermion and
source indices; apply (1) to that link; keep the resulting factor on all
its remaining neighbors. Sum repeated source data only after these
signed contractions. Finite sums, Berezin integration and normalized
compact Haar integration commute. Consequently this procedure returns
exactly each of the thirteen bilinears of PR #228, Section 5. Factors
created by elimination can couple many links. No bound on that growth
or practical full-lattice running time is asserted here.

There is no legitimate intermediate replacement of a single adjoint
factor by its Haar mean when another factor uses the same link. In
particular every source and its conjugate contribute to the same
one-link moment in (1). The signed terms that cancel below would be
lost by that replacement or by taking absolute values first.

## 2. Complete twelve-coordinate Wilson fine fixture

The fine block retains all four spinors and all three adjoint colors.
It is the same one-spatial-site Wilson fine formula used in PR #228,
but its first spatial link is now a full Haar variable. The second and
third adjoint links are

\[
\begin{pmatrix}0&0&1\\0&1&0\\-1&0&0\end{pmatrix},
\qquad
\begin{pmatrix}1&0&0\\0&0&-1\\0&1&0\end{pmatrix}
\begin{pmatrix}0&0&1\\0&1&0\\-1&0&0\end{pmatrix}.
\tag{6}
\]

They do not commute. At the admissible bare mass zero, the complete
fine matrix is

\[
D_{ff}=4I-\frac12\sum_{i=1}^3
\big[(1-\gamma_i)\operatorname{Ad}(U_i)
 +(1+\gamma_i)\operatorname{Ad}(U_i)^T\big],
\qquad A_{ff}=C_fD_{ff}.
\tag{7}
\]

No temporal hop occurs inside this fine same-time block. The original
temporal boundary signs belong to its retained coupling blocks, which
are not identified with this fixture. The complete original temporal
histories stay in the general algorithm of Section 1.

The explicit Clifford convention is the inherited PR #228 convention:

\[
\gamma_0=\operatorname{diag}(1,1,-1,-1),\qquad
\gamma_i=\begin{pmatrix}0&i\sigma_i\\-i\sigma_i&0\end{pmatrix},
\quad
C=\begin{pmatrix}0&\epsilon\\\epsilon&0\end{pmatrix},
\quad
\epsilon=\begin{pmatrix}0&1\\-1&0\end{pmatrix}.
\tag{8}
\]

The coordinate ordering is spin followed by color.
\(\operatorname{Pf}(C_f)=-1\) in this ordering. The source coefficient
for any ordered even list of coordinate indices is the complementary
principal Pfaffian multiplied by the sign of the sum of those indices
and divided by \(\operatorname{Pf}(C_f)\). This follows either by
expanding the full bordered Pfaffian or by moving the ordered sources
through the Gaussian Grassmann monomials. The implementation checks
the entire source polynomial independently by direct Grassmann
multiplication at an exact unit-quaternion point.

All even-source degrees are present:

\[
\binom{12}{0}+\binom{12}{2}+\binom{12}{4}
 +\binom{12}{6}+\binom{12}{8}+\binom{12}{10}
 +\binom{12}{12}
=1+66+495+924+495+66+1=2048.
\tag{9}
\]

Thus the four-source cubic family and the six-source mass-contact
family are included in full. The coefficient of every source list is
a polynomial, even when a retained vacuum Pfaffian is zero. The mass
derivative is the derivative of this complete coefficient polynomial;
its recursion includes both terms of the product rule at every
Pfaffian pairing.

For the complete two-source coefficients, (3) leaves a shared set of
thirty-five monomials. The exact Haar tensor between these monomials
is a \(35\times35\) rational matrix with 197 nonzero entries. Contracting
its two coefficient arrays gives the entire \(66\times66\) Hermitian
Haar tensor. Its rank is nineteen, as is the coefficient array rank;
450 upper-triangular entries have negative real part. This is an
evaluated tensor with all source indices open, not a selected scalar
source test. Its singularity concerns this auxiliary source Gram and
has no implication for the physical response determinant.

The complete 2048 source coefficients use 6307 pairing-product
evaluations in the specified memoized Pfaffian recurrence. Each is
entered when its matrix-entry factor is nonzero; the complementary
coefficient may still vanish. Their complete first mass derivatives
use 7315 additional product-rule evaluations. These are exact
recurrence counts for this fixture; they are not minimum operation
counts or a wall-clock comparison against direct Ward, and do not
imply an asymptotic speedup.

## 3. Thirteen signed contractions after common tensor reuse

The following six auxiliary scalar polynomials are labeled
`fixture_c1`, `fixture_c2`, `fixture_s1`, `fixture_s2`, `fixture_tau1`,
`fixture_tau2` in all machine-readable files. These labels are never
the physical original readouts.

To test the actual Clifford row structure, each of four auxiliary
boundary labels has all six oriented clover planes. Each clover's four
assigned holonomies are equal to a specified signed product of a
constant matrix, \(U\), and a constant matrix, where the constant
matrices are \(I,i\sigma_1,i\sigma_2,i\sigma_3\). The complete assignment
is the explicit deterministic formula in `auxiliary_source_rows()`.
These are boundary row data, not a claim that all four assignments
come from the original lattice links. Each clover obeys precisely

\[
F=\frac18\sum_{\text{four leaves}}(U_p-U_p^{-1}),
\qquad \chi=\gamma(F)\lambda,
\quad S_0=\gamma_0(\chi^B-\chi^E),
\quad T_0=\gamma_0\chi^E.
\tag{10}
\]

The central differences use the difference of the third and fourth
boundary rows divided by two. All four spinor outputs of each
two-source coefficient are retained. The two traces are exactly
\(\operatorname{tr}(C\mathcal G)\) and
\(\operatorname{tr}(C\gamma_0\mathcal G)\).

The six exact Haar means, in the order above, are

\[
\left(\frac{2020}{3},\frac{8609}{3},\frac{305}{6},
 -\frac{11417}{6},-\frac{1193}{12},\frac{4357}{4}\right).
\tag{11}
\]

The complete twenty-one independent pairings, including the requested
thirteen-pattern subset and the eight additional pairings available
from the same signed calculation, form

\[
\frac1{105}
\begin{pmatrix}
9294442364&53117808&672615894&-211939930&-48488926&-2543476182\\
53117808&1445264696&89204300&-409891546&-66867254&160786999\\
672615894&89204300&118560410&-9189437&-28228015&-324786727\\
-211939930&-409891546&-9189437&1989154471&-109306887&504377296\\
-48488926&-66867254&-28228015&-109306887&73449440&-199939154\\
-2543476182&160786999&-324786727&504377296&-199939154&4679666157
\end{pmatrix}.
\tag{12}
\]

In particular the three signed pairings

\[
\langle\texttt{fixture\_s2}\,
        \overline{\texttt{fixture\_s1}}\rangle=-\frac{9189437}{105},
\]
\[
\langle\texttt{fixture\_s2}\,
        \overline{\texttt{fixture\_c1}}\rangle=-\frac{42387986}{21},
\qquad
\langle\texttt{fixture\_s1}\,
        \overline{\texttt{fixture\_c1}}\rangle=\frac{224205298}{35}
\tag{13}
\]

have both signs in the same complete calculation. Positivity of the
Gram matrix did not determine those signs. The source polynomials
share eighty-four monomials; their Haar moment tensor has 1016
nonzero entries. No quadrature nodes are used.

For the signed pairing in the first line of (13), coefficient
collection followed by the Haar moments gives exactly

\[
\frac{2995163663}{420}-\frac{3031921411}{420}
=-\frac{9189437}{105}.
\tag{13a}
\]

Taking coefficient absolute values first instead yields
\(1004514179/70\), which contains no orientation. These numbers
are obtained from the complete two-source polynomials, including
both full Pfaffian copies.

The exact sparse rational contraction counts after the polynomials
have been formed are:

| Evaluated output | Distinct nonzero moments | Reused product terms | Fresh pair product terms |
|---|---:|---:|---:|
| All 2211 independent entries of the open source tensor | 54 | 53558 | 228064 |
| Thirteen auxiliary readout pairings | 139 | 7082 | 12807 |
| Twenty-one auxiliary readout pairings | 139 | 7746 | 20690 |

The specified reused evaluation first multiplies the source coefficient
array by the common Haar moment matrix, then contracts the requested
pairs with the conjugated coefficient array. The comparator evaluates
each requested coefficient pair directly against its nonzero moment.
Both are executed and checked to agree exactly. These counts omit
polynomial formation and integer bit complexity. They establish reuse
inside this finite contraction, not a total implementation speedup.
All coefficients are rational or Gaussian rational; the roundoff
error of these computations is exactly zero. The positive diagonal
factorization of the moment matrix is recorded, and the singular
source Gram is never inverted.

For an explicit independence check, the determinant-pattern products
of the means in (11) are

\[
\left(-\frac{11417}{6}\right)\left(-\frac{1193}{12}\right)
-\frac{305}{6}\frac{4357}{4}=\frac{4816913}{36},
\]
\[
\frac{2020}{3}\frac{4357}{4}
-\frac{8609}{3}\left(-\frac{1193}{12}\right)
=\frac{36673957}{36}.
\tag{14}
\]

These use two independent Haar variables. Replacing them by same-link
pairings gives different values, which are separately checked. The
nonzero second value in (14) is an auxiliary method check, not an
exclusion of the physical determinant.

## 4. Source and normalization contacts

The exact left-link derivative follows from

\[
\frac{dU}{d\varepsilon}\bigg|_{0}=T_aU,
\qquad T_a=-i\sigma_a/2.
\tag{15}
\]

It is tangent to (3). Differentiating the complete source polynomial
includes the action derivative, every changed clover row, and both
source endpoints. The verifier compares this derivative with the sum
of those three terms, and checks their signed Haar sum by integration
by parts. The action-only term does not reproduce the total source
derivative. The full mass derivative is also checked against the
Grassmann insertion of the complete mass bilinear, for all 2048 source
coefficients.

In the physical application, gauge-weight and mass derivatives act on
the original weight as well. The link contraction is linear, so the
same product rule commutes with it. Differentiating normalized values
still requires the original partition-function and actual-current
normalization contacts. This procedure retains them; the fixture's
unweighted Haar means are not substituted for them. In particular it
does not replace \((Z_Nc_2)^2\) by a local Gram diagonal.

## 5. Acceptance boundary

The evaluated local tensor supplies exact signed building blocks and
an auditable reuse calculation. To obtain a physical endpoint result,
the remaining link network must still be contracted, or bounded with
signed centers and an error small relative to the same complete
\((Z_Nc_2)^2\). Neither the numerical size nor the sign of (11)--(14)
provides that missing step. No original mass bracket, determinant
margin, or admissible asymptotic tuned family has been proved here.
The ledger and the reviewed score remain unchanged.
