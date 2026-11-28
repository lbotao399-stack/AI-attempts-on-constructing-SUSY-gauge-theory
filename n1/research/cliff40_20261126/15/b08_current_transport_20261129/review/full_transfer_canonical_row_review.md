# Distinct review of the complete canonical-row transfer inequality

29 November 2026, Asia/Shanghai. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root`.
Author reviewed: `/root/temporal_mass`.
Task `cliff40-15`, Issue 149, PR 166; original Wilson--Majorana route.
Immutable input: `5adae318448dc7b80b2eb4d7273e38c138725f3f`.

Reviewed manuscript: `physical/full_transfer_canonical_row_inequality.md`.
Frozen SHA-256:
`93c7c2a10960618a687bb3355a9eaa0b2d6757c2bd77f68474f09791082fac64`.
The separate receipt binds the final checker, its exact replay, both
immutable dependencies and the whole-source placement companion.

## Decision and attribution

Accept equations (4)--(14), including (11a)--(11b), for their stated
complete-operator, physical-input, and auxiliary-example scopes.
They prove no physical numerator sign, parity-sector gap, original
mass-existence criterion, or additional completion credit.

This is a distinct internal AI mathematical review, not external human
refereeing or formal certification. The root suggested investigating
a linear density consequence of the canonical cone. After the author
obtained the row-contact and full-sum formulas, the root independently
derived their coefficient matrices and the auxiliary negative quadratic
form. The root requested explicit charged-output interpretation and
complete number-grading boundary commutators. The electric agent
independently checked the six kinetic correction signs. These shared
suggestions are disclosed; they are not counted as separate discoveries.

## 1. Full sum and density order

Moving the density through both complete canonical blocks uses the
inverse conjugation matrix. In the anticommutator, its coefficient is
exactly

\[
\begin{pmatrix}I&0\\0&-I\end{pmatrix}
-\frac12\left[
S^{-1}\begin{pmatrix}I&0\\0&-I\end{pmatrix}
+\begin{pmatrix}I&0\\0&-I\end{pmatrix}S^{-1}
\right]
=\begin{pmatrix}
I-B_m^{-1}&0\\
0&B_m^T-I+PB_m^{-1}P^\dagger
\end{pmatrix}.
\]

The sign and transpose in the lower block were checked directly from
the full inverse in the input source. Both blocks commute with the
Fock density as numerical coefficient matrices, so their positive
order can be inserted between the complete canonical columns without
a commutativity assumption on `B_m` and `P`. The lower pairing term
is retained. The two lower bounds are `m/(1+m)` and `m`, respectively.

Every bare canonical row commutes with `K^(1/2)` and with v. The
identity is linear in the density. Its multiplication by v and full
kinetic congruence therefore give manuscript (7) with coefficients
`1/(1+m)` and `1+m`. This step does not assign a Gaussian conjugation
matrix to the integrated transfer and uses no inverse kinetic power.
It is valid at every original volume and positive beta in the stated
nonnegative bare-mass interval.

## 2. Physical trace and complete current placement

For the physical trace of the operator inequality, the input basis is
physical while the output norm after a bare canonical row is kinematic.
The manuscript explicitly retains that charged intermediate space.
The complete sum is gauge invariant. Cyclicity on the right of (8)
uses only the bounded summed number operator and the trace-class power
`T^N`; it does not require the number operator to commute with T.

The analogous insertion of the entire thermal current column is
legitimate as a quadratic-form application of (7), but its resulting
number--transfer anticommutator has no asserted sign. Direct use of
the canonical anticommutation relations gives both `-2` and `+2`
terms in (11a), and the remaining `[sum(c^dagger c-c c^dagger),T]`
terms. The Leibniz rule adds both boundary commutators in (11b).
The density pairing makes these commutators nonzero in general.
Consequently no fermion-degree or output-spinor `gamma_0` estimate
has been inferred from the canonical grading.

## 3. Weighted row identity and all kinetic corrections

Independently expanding the square

\[
[F_m^{\mathrm{can}},h(U)c]^\dagger
(F_m^{\mathrm{can}})^{-1}
[F_m^{\mathrm{can}},h(U)c]
\]

and applying the two full mixed canonical anticommutators leaves the
scalar contact
`h(U)(I-(S^(-1))_(11))h(U)^dagger`.
The upper full block is `B_m^(-1)`, giving (9) exactly. No hypothesis
that h commutes with `B_m` is used. The creator order has the lower
full inverse block, and hence the nonpositive contact in (10).
Replacing an adjoint-closed Majorana source by an annihilation row
would not preserve this identity's claimed sign.

The six terms in (11) were checked by separately expanding the first
quadratic density term, the second one, and both anticommutator
orders. The first and third displayed terms retain an unexpanded
right kinetic factor; this accounts for the quadratic commutator
products that would appear in an eight-term expansion. None is missing.
The combined correction is Hermitian and vanishes for a coefficient
row independent of the gauge field. The manuscript does not apply
the multiplication-row theorem to the differential electric primitive.

## 4. Independent exact auxiliary calculation

The counterexample acts on the complete two-state auxiliary gauge
space and all 64 occupations of six complex modes. The full canonical
row contains each of the six modes with coefficient `1/6`. Its
canonical contact is therefore `1/6`.

Taking a quadratic form on the full Fock vacuum leaves the entire
two-by-two gauge matrix

\[
\frac{(1+m)^5}{6}
\left[(1+m)\frac19\begin{pmatrix}5&4\\4&5\end{pmatrix}
-\frac19\begin{pmatrix}5&-4\\-4&5\end{pmatrix}\right].
\]

The two matrices have quadratic forms `2/9` and `2` on `(1,-1)^T`.
Thus the full-operator expectation is exactly

\[
\frac{(1+m)^5}{6}\left[\frac{2(1+m)}9-2\right]
=\frac{(1+m)^5(m-8)}{27}
=-\frac{20735\,2593^5}{27\,2592^6}<0
\qquad\left(m=\frac1{2592}\right).
\]

All operators remain defined on all 128 states. This is a test vector
witnessing failure of an unrestricted weighted extension. It is not
a Wilson gauge configuration or a calculation of a physical Ward
readout. It leaves open a bound using the actual coefficients, their
complete corrections, and the actual physical current column.

## 5. Verification and acceptance boundary

The companion receipt records a replay of the author's complete exact
checker and verifies the manuscript and source hashes. The corrected
checker uses exact rational and Gaussian-rational arithmetic. Its
original floating reciprocal and the subsequently interrupted slow
symbolic evaluation are preserved in the author's correction record.
Finite algebra checks do not establish volume uniformity; the complete
operator derivation above is the basis for the stated all-volume claim.

The theorem is accepted only in the stated positive-mass canonical-row
scope. The original magnetic and electric coefficients, both coherent
orders, thermal boundary factors, and mixed physical readouts still
require the separate relative estimates. No whole open B08.3 leaf is
completed. The score remains `1011/25=40.44`.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root`.
