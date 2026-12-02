# Canonical-factor electric connection, curvature, and spatial localization

2 December 2026. Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
`/root/halo_source_transport`.
Research continuation of Issue 150 and B08.3.3. This is a full original-source
calculation. No score claim is made.

**Attribution.** The exact normalized electric source, its two coherent
orders, scalar Wilson-density cancellation, and a volume-independent
positive-square-root connection bound are already proved in
`current/sources/concurrent_complete_fermion_connection_bound.md`, read at
`7e9f165bab5eae628409d158ba6c9ec9f38cc2ce`, blob
`b7e7c968cc452a532f16d1cd9d17a63f1cb0ea88`. Those are inherited results.
The new calculations below use the original canonical Gaussian factor to
give an explicit connection with a sharper bound, its exact curvature,
and exponential spatial coefficient localization. Their placement does
not by itself prove a current-relative heavy-halo comparison.

## 1. The full canonical factor and its derivative

Use every original canonical annihilator in `c`, and the full exterior-power
operator `Gamma`. The original factor from the complete response theorem is

\[
\begin{aligned}
F_m^{\rm can}&=LL^\dagger,\\
L&=e^{-c^TA_{\rm can}c/2}(\det B_m)^{1/2}\Gamma(B_m^{-1/2}),\\
B_m&=(m+4)I-\tfrac12\sum_{i=1}^3(T_i+T_i^\dagger)
\succeq(1+m)I,\qquad m>-1.
\end{aligned}
\tag{1}
\]

Every source row remains on the entire original Fock space. The difference
between balancing by `L` and by the positive square root of the density
is the full unitary matrix `(F_m^can)^(-1/2)L`; no occupation is removed.

For an original Haar derivative `D`, exact differentiation gives

\[
\begin{aligned}
L^{-1}(DL)={}&
\tfrac12\operatorname{tr}(B_m^{-1}DB_m)I
+c^\dagger B_m^{1/2}(DB_m^{-1/2})c\\
&-\tfrac12c^TB_m^{-T/2}(DA_{\rm can})B_m^{-1/2}c.
\end{aligned}
\tag{2}
\]

The annihilation quadratics commute with one another, so differentiating
their exponential produces the last term with its displayed factor one
half. The derivative of the full exterior-power operator produces the
number term in (2), including every exterior degree. The determinant
derivative is the first term.

The exact Sylvester integral needed for the number coefficient is

\[
B_m^{1/2}(DB_m^{-1/2})
=-\int_0^\infty e^{-sB_m^{1/2}}(DB_m)
 B_m^{-1/2}e^{-sB_m^{1/2}}\,ds.
\tag{3}
\]

For example, differentiating `B_m^(1/2)B_m^(-1/2)=I` and the square of
`B_m^(1/2)` proves (3) without assuming `DB_m` commutes with `B_m`.
Its complete trace norm consequently satisfies

\[
\|B_m^{1/2}(DB_m^{-1/2})\|_1
\le\frac{\|DB_m\|_1}{2(1+m)}.
\tag{4}
\]

## 2. The original electric source in this frame

The connection in this section is always the explicit anti-Hermitian
matrix

\[
\frac{L^{-1}(DL)-[L^{-1}(DL)]^\dagger}{2}.
\tag{5}
\]

The original normalized annihilator row becomes `L^(-1)cL`; its creator
order is its adjoint. Since the pairing exponential commutes with an
annihilator, this row is exactly the corresponding row of `B_m^(-1/2)c`,
with norm at most `(1+m)^(-1/2)`.

The complete annihilator and creator electric primitives obey

\[
\boxed{\begin{aligned}
L^{-1}\{D,cF_m^{\rm can}\}L^{-\dagger}
&=2(L^{-1}cL)
 \left(D+\frac{L^{-1}(DL)-[L^{-1}(DL)]^\dagger}{2}\right),\\
L^{-1}\{D,F_m^{\rm can}c^\dagger\}L^{-\dagger}
&=2\left(D+\frac{L^{-1}(DL)-[L^{-1}(DL)]^\dagger}{2}\right)
 (L^{-1}cL)^\dagger.
\end{aligned}}
\tag{6}
\]

These are equalities of differential operators, retaining the displayed
order. To verify the first, its multiplication coefficient is

\[
\begin{aligned}
&L^{-1}c(DF_m^{\rm can})L^{-\dagger}
-2(L^{-1}cL)(DL^\dagger)L^{-\dagger}\\
&\quad=(L^{-1}cL)
 \{L^{-1}(DL)-[L^{-1}(DL)]^\dagger\}.
\end{aligned}
\tag{7}
\]

The second follows by taking adjoints and using `D^dagger=-D`, or by
the same product rule. All cubic terms are contained exactly in the
product of the original row and the quadratic connection. They are not
removed by differentiating a normalized row alone.

For the original scalar spatial Wilson weight, replace `L` throughout
by `sqrt(v)L`. Its logarithmic derivative contributes
`(D log v)I/2` to (2), which is real and cancels from (5). Equation (6)
therefore also balances the complete original source `vF[lambda]`.
All four spinor positions, both incident bonds, and the original
Clifford coefficients can be restored by their unchanged linear sums.

## 3. A sharper full-Fock connection norm

The scalar trace in (2) is real and does not enter (5). The anti-Hermitian
number coefficient has trace zero, since

\[
\operatorname{tr}[B_m^{1/2}(DB_m^{-1/2})]
=-\tfrac12\operatorname{tr}(B_m^{-1}DB_m)\in\mathbb R.
\tag{8}
\]

For a trace-zero anti-Hermitian one-particle coefficient, its complete
number operator has norm one half of that coefficient's trace norm:
the imaginary occupation eigenvalues range over every subset, with
opposite total extreme values. Equations (4) and (8) therefore bound
the number contribution to (5) by `||DB_m||_1/[4(1+m)]`.

For an antisymmetric pairing coefficient, the skew pairing term in (5)
has norm one quarter of its trace norm. Indeed its full canonical
pairing normal form contains commuting two-mode blocks; a block with
singular value `s` contributes eigenvalues `0,0,is/2,-is/2`.
All blocks and occupations remain. Thus

\[
\boxed{
\left\|\frac{L^{-1}(DL)-[L^{-1}(DL)]^\dagger}{2}\right\|
\le\frac{\|DB_m\|_1+\|DA_{\rm can}\|_1}{4(1+m)}.}
\tag{9}
\]

The original one-bond derivative has both trace norms at most four.
The actual two-incident current derivative has both at most eight.
Consequently its connection norm is at most `4/(1+m)`, and at the
requested endpoint the exact bounds are

\[
\boxed{m=-\tfrac12:\quad
\text{one original bond: }4,\qquad
\text{actual two-incident derivative: }8.}
\tag{10}
\]

At `beta=4 log N`, one annihilator-row connection term in (6), including
its original `1/beta`, has the absolute bound

\[
\frac{2\sqrt2\cdot8}{4\log N}
=\frac{4\sqrt2}{\log N}.
\tag{11}
\]

Equation (11) is an absolute coefficient bound, not a ratio to a current
correlator. Summing current rows or dividing by an exponentially small
current signal is not justified by it.

## 4. Exact configuration-space curvature

For two original link derivatives `D,E`, write the connection each time
as the explicit expression (5). The Maurer--Cartan identity for
`L^(-1)dL` gives the exact connection curvature

\[
\begin{aligned}
&D\frac{L^{-1}(EL)-[L^{-1}(EL)]^\dagger}{2}
-E\frac{L^{-1}(DL)-[L^{-1}(DL)]^\dagger}{2}\\
&\quad-\frac{L^{-1}([D,E]L)-[L^{-1}([D,E]L)]^\dagger}{2}\\
&\quad+\left[
\frac{L^{-1}(DL)-[L^{-1}(DL)]^\dagger}{2},
\frac{L^{-1}(EL)-[L^{-1}(EL)]^\dagger}{2}\right]\\
&=-\frac14\left[
L^{-1}(DF_m^{\rm can})L^{-\dagger},
L^{-1}(EF_m^{\rm can})L^{-\dagger}\right].
\end{aligned}
\tag{12}
\]

This includes the noncommuting left/right Haar bracket with its actual
sign. Scalar `v` changes each balanced score by a scalar, hence does not
change the commutator in (12). The inherited full balanced-score bound
is `12/(1+m)` for a two-incident derivative. Therefore the curvature
norm is at most `72/(1+m)^2`, which is `288` at `m=-1/2`. For two
individual-bond derivatives the endpoint bound is `72`.

Along every finite piecewise smooth original-link path, the differential
equation with generator minus (5) has a unitary solution on the entire
Fock space. Its norm is exactly one. For a path generated by the actual
two-incident derivative, the difference from the identity is bounded by
the smaller of two and eight times its original-generator path length.
For a coordinate rectangle generated by two commuting original
derivatives, the difference of its two path transporters is bounded by
the smaller of two and `288` times its area. This follows by varying
one edge of its unitary parallel transport; the resulting integral
contains exactly (12), conjugated by unitaries. No thermal-arc inverse
or full-Fock condition number occurs.

The generally nonzero right side of (12) also shows why one cannot
choose a single global frame which removes this connection along all
link directions.

## 5. Exponential spatial coefficient localization at the endpoint

Consider one original derivative, supported on the endpoints of its
one or two differentiated bonds. Multiply each original spatial
site row by `(13/12)` raised to its graph distance from that support;
apply the same positive weight to every spin and color at that site.
The following statements concern coefficients of the complete operators,
not a restriction of their modes.

At `m=-1/2`, conjugating `B_m` by either this weight or its inverse
changes it in operator norm by at most

\[
3\left(\frac{13}{12}-1\right)=\frac14.
\tag{13}
\]

The real part of the conjugated matrix is consequently at least `I/4`.
The resolvent formula for the inverse square root then gives weighted
inverse-square-root norm at most two. The square root of this conjugated
matrix has real part at least `I/2`: use

\[
\operatorname{Re}\sqrt{B}
=\frac1\pi\int_0^\infty s^{-1/2}
 \left[I-s\operatorname{Re}(B+sI)^{-1}\right]ds
\succeq\frac12I
\tag{14}
\]

when `Re B>=I/4`. Thus its exponential semigroup has norm at most
`exp(-s/2)`. These integral arguments apply to the finite complete
one-particle matrices; both weighted conjugations are exact similarities.

Place the positive spatial weight on **both** sides of each coefficient
in (2). The derivative matrices are supported where the weight equals
one. Formula (3) and the preceding two bounds give

\[
\begin{aligned}
\text{weighted trace norm of }
B_m^{1/2}(DB_m^{-1/2})
&\le2\|DB_m\|_1\le16,\\
\text{weighted trace norm of }
B_m^{-T/2}(DA_{\rm can})B_m^{-1/2}
&\le4\|DA_{\rm can}\|_1\le32.
\end{aligned}
\tag{15}
\]

The first bound follows by integrating `2 exp(-s)` and the second by
the two inverse-square-root bounds. Hence every coefficient block
between two site sets decays by the product of their inverse weights,
with the constants in (15). The anti-Hermitian number coefficient has
the same weighted trace bound because the weight is self-adjoint.
This is volume-independent exponential spatial localization of the
complete connection coefficient; it does not remove its configuration-
space curvature or change a temporal source placement. These estimates
concern one original spatial slice. They do not price temporal
plaquettes or an entire four-dimensional repair halo.

## 6. The exact thermal placement and the surviving obstruction

The canonical-frame change `(F_m^can)^(-1/2)L` is unitary and gauge
covariant on the full original space. It conjugates the potential-centered
transfer exactly to

\[
\sqrt v\,L^\dagger K\sqrt v\,L.
\tag{16}
\]

It must also conjugate each entire marked source and both original
thermal arcs. The complete current norm is invariant under this
simultaneous transformation. A further pathwise unitary which removes
(5) changes the adjacent kinetic kernels by its two endpoint unitaries.
It is not scalar multiplication at the existing reflected thermal cut.

This distinction is visible in the already published three-mode
Gaussian obstruction. For its scalar one-particle number coefficient
`b` and pairing variation on modes two and three, the exact factor
derivative is `-c_2c_3/b`. Thus its connection and balanced score are

\[
\begin{aligned}
\frac{L^{-1}(DL)-[L^{-1}(DL)]^\dagger}{2}
&=-\frac{c_2c_3-(c_2c_3)^\dagger}{2b},\\
L^{-1}(DF)L^{-\dagger}
&=-\frac{c_2c_3+(c_2c_3)^\dagger}{b}.
\end{aligned}
\tag{17}
\]

Both commute with the normalized elementary row `b^(-1/2)c_1`.
The complete raw differentiated source is nevertheless

\[
-b^{-3/2}c_1\{c_2c_3+(c_2c_3)^\dagger\}
=b^{-3/2}(-c_1c_2c_3+c_1c_2^\dagger c_3^\dagger),
\tag{18}
\]

and is nonzero. Unitary connection transport leaves that elementary
row fixed. It transfers the Hermitian score in (17) to the derivatives
of the two endpoint density factors of the adjacent kinetic kernel.
It therefore preserves, rather than contradicts, the published full
six-row, sixteen-state two-arc counterexample. That fixture contains two
bosonic values and all eight Fock states. The local eight-state verifier
here checks (17)--(18); it does not rerun that fixture's full thermal
inequality.

In particular an analytic unitary Gaussian multiplier cannot be moved
through a kinetic half-factor merely by applying the known fundamental-
link estimate to its operator norm. Its complete Peter--Weyl expansion
contains arbitrarily many shifts. The inherited first logarithmic
kinetic moment prices the complete fundamental squared error and the
complete adjoint bilinear error. It does not price an arbitrary analytic
unitary's whole expansion. Exact cancellations of the original density
and all source contacts would have to be maintained in any such use.

The original color-traced residual retains the differentiated full
source and the centered score in their ordered positions. Equations
(6), (9), (12), and (15) identify and bound their local connection,
but they do not identify the changed source with a bounded multiplier
on the already propagated current. That source-to-cut comparison,
including both original arcs and the complete signed normalization,
remains unproved here.

## Verification and sources

`verify_canonical_electric_connection.py` checks 53 exact identities
using the complete eight-state Fock algebra of three modes. It uses
nonreal pairing, a noncommuting positive number-matrix tangent, every
canonical row, both original source orders, all CAR contacts, scalar
weight cancellation, and the complete raw cubic mark in (18). This
finite algebra fixture is not an interacting gauge calculation.

The inherited derivative budgets, canonical factor, and coherent
orders are from `polynomial_full_current_response.md`, equations
(21)--(23), same immutable source commit, blob
`30eacc3a0a63b289689f6081e673376358205ea8`. The source has been read
in full. The exact ordered color residual is
`complete_adjoint_bilinear_and_score.md`, equations (20)--(21), blob
`3ed2f6fe864bbe0926cdd6a2c53373b87c7237e7`, and
`additive_sources/complete_color_traced_remainder.md`, blob
`82d971e5d800ed2eab2121ef6b3b9adf6c194d92`. The complete current
and point-split cubic convention is `current_and_ward.md`, blob
`05529a8a27a14f7d99d927dc5f1daac5a51e85f5`.

The full sixteen-state counterexample is
`gaussian_slice_source_comparison_obstruction.md`, PR292 head
`2c176c5f0366f673052eabea30a6cc0397d39f59`, blob
`84c8dec1894e5f23b62966f5cb748b2b6e257329`. Its elementary-to-cubic
two-arc failure is inherited and is not counted as a new result.
