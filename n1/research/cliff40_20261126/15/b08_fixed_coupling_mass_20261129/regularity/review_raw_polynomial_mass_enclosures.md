# Independent analytic review of the complete raw mass-coefficient bounds

29 November 2026. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/fixed_regularity_31`.
Scientific input: PR 209, `aad702ebd2ead6444967c0ba198f9ce6bb843c8b`.

Reviewed proof: `../response/raw_polynomial_mass_enclosures.md`.
Length: 10,109 bytes. SHA256:
`82dbbf12f9a29e5de16bdd50ef3bc88ca70ebeb0714365786109274e4988d1ea`.

**Decision: the coefficient and variation upper bounds are valid at the
stated original physical scope.** No actual slope sign, endpoint sign,
regular small-residual mass, or completion increment follows. This is a
distinct internal AI analytic review, not external human refereeing or
formal verification.

## 1. The coefficient step is direct

I independently read the imported complete-current proof at the declared
input, Git blob `6e86f5e8e26474f11afa0abf7e01cda51a86f7ff`.
Its fixed-base factorization, full coherent source, gauge-density
derivative, physical moment bound and half-step trace allocation are the
imports used here. The new proof does not infer coefficient bounds from
an operator-norm majorant for complex mass, which would be insufficient.

On every complementary exterior degree, the fixed-base balanced body is
an exterior power of `I+z B_m^{-T}`. Diagonalizing the positive real-base
matrix therefore bounds each order-k coefficient by its elementary
symmetric sum, at most `binom(6N^3,k)/(1+m)^k`. All occupation degrees
are retained, including zero and full occupation. The coefficient above
the finite degree is exactly zero. Congruence by the fixed pairing factor
introduces no mass derivative and preserves the bound in the prescribed
balanced norm.

The diagonalization is used only for the coefficient estimate. Gauge
differentiation is handled before any diagonalization-dependent derivative
is taken: the rank-one exterior variation has one creation row, one fewer
exterior degree, and one contraction row. Its coefficient therefore costs
`binom(6N^3-1,k)`, multiplied by the trace norm of the complete balanced
one-particle variation. The two pairing-endpoint derivatives each retain
`binom(6N^3,k)`. Their respective budgets are exactly

\[
\frac8{1+m}\binom{6N^3-1}{k}(1+m)^{-k},\qquad
\frac4{1+m}\binom{6N^3}{k}(1+m)^{-k},\qquad
\frac4{1+m}\binom{6N^3}{k}(1+m)^{-k}.
\]

Adding them proves the displayed `16/(1+m)` bound. Both pairing
endpoints remain present. Fixed-base balancing factors are not silently
differentiated or substituted for moving physical source factors.

## 2. The physical trace and density count remain the original ones

The canonical source identity used is the inherited full coherent
polynomial. Its hopping-field conversion factors cancel before the
coefficient estimate; coincident canonical contractions remain those of
that complete polynomial. The reflected probe uses holomorphic
continuation with the original canonical creation operators.

The inherited electric primitive has a genuine adjacent real half-step
for every unbounded `J`, in both orders. Coefficient extraction only
changes the bounded middle factor. Consequently the same Schatten
allocation at exponent `2N` applies to each ordered mass allocation, with
the original two thermal arcs, both current orientations and the
complete physical partition `Z_m`.

There are exactly N density positions: each current replaces its original
source-bearing density. It does not add a factor. Summing all allocations
gives exactly

\[
\sum_{k_1+\cdots+k_N=k}
\prod_{j=1}^{N}\binom{6N^3}{k_j}
=\binom{6N^4}{k}.
\]

The two original current budgets and spatial sink sum yield `2^22 N^5`.
All mixed electric/magnetic terms and the original centered-difference
signs are retained before taking the upper bound. No probability sign
inequality is applied to a signed current functional.

## 3. Two histories and the three exact variation enclosures

The numerator and determinant remain differences of two products of
separately integrated amplitudes. Their coefficient convolution is

\[
\sum_j\binom{6N^4}{j}\binom{6N^4}{k-j}
=\binom{12N^4}{k},
\qquad
2(2^{22})^2=2^{45}.
\]

Thus the two-history normalization is exactly `Z_m^2`, with the real
base kept fixed. The bound does not replace two gauge histories by one.

Summing the coefficients of orders at least one gives the determinant
variation. Summing the differentiated coefficients of orders at least
two gives the numerator slope variation; the factor is exactly
`12 N^4/(1+m)`, producing `12*2^45 N^14/(1+m)`. Removing the constant
and linear terms gives the finite Taylor remainder. These are finite
polynomial sums valid for every complex shift; no shifted partition is
divided out and no partition zero-free disk is silently required.

The proof correctly distinguishes the raw derivative from

\[
\partial_m(P/Z_m^2)
=P'/Z_m^2-2(P/Z_m^2)\partial_m\log Z_m.
\]

At the prescribed coupling the exact substitution in its equation (17)
is correct. It changes no coupling constant and excludes no exceptional
parameter. The full Pfaffian/source derivatives remain encoded in the
raw polynomial coefficients.

## 4. Independent exact algebra controls

I wrote and executed

```sh
python3 -I -B regularity/verify_coefficientwise_review.py
```

with SymPy 1.14.0. Both declared exact control groups pass. The verifier
uses the complete three-mode, eight-state Fock space, all complementary
exterior degrees and all mass coefficients. Its rank-one spatial
variation does not commute with the base matrix, and its nontrivial
pairing factor makes the density coefficients noncommuting.

The first group checks the coefficient bounds directly, the one-fewer-
degree middle derivative, both pairing-endpoint derivatives and their
sum. Operator inequalities are checked by exact rational Schur
complements, including singular pivots; no floating-point eigenvalue
test is used. A separate direct differentiation of the full density
matches the sum of all three gauge terms.

The author suggested, and I independently checked, the additional exact
control within that same group: the scalar polynomial `4z` obeys
`|4z|<=(1+|z|)^2` because the difference is `(|z|-1)^2`, yet its linear
coefficient is four, exceeding `binom(2,1)=2`. Thus the radial majorant
alone would not justify the new coefficient bounds. The direct exterior
coefficient argument is essential.

The second group keeps two source-bearing and two ordinary density
positions in their noncommuting order. It checks every coefficient of
the complete four-position trace against the same four-position base
partition. It also checks the complete two-history coefficient
convolution and the `2^45` normalization arithmetic.

These are auxiliary finite algebra controls, not a physical four-period
regulator, a gauge-field sample, a representation replacement or a
physical endpoint evaluation. They do not replay or add to the inherited
869 check groups. The arbitrary-N theorem is established by the written
argument and its imported physical suppliers.

Verifier SHA256:
`49de29c2ce694140ef7526f05a06f6bc78ce04d92f6088dec6325c5f7af10d24`.
Recorded result: `coefficientwise_review_checks.json`, SHA256
`b4640e5fe51c802a5e1e8eab2dc3069438bf99ff990ae1032381c251aa8b4b9d`.

## 5. Acceptance boundary

The proof supplies actual upper bounds for complete mass coefficients
and their local variation at `beta_N=4 log N`. It does not give the signed
candidate numerator, its signed slope, or a nonzero determinant anchor at
a candidate selected for a small residual. The bounds can transport those
data once obtained. They neither supply them nor guarantee that the
original strict-witness search terminates.

Accepted increment: **0**. Reviewed score: **40.44**. The ledger, original
acceptance and parallel PR 210 work remain unchanged.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root/fixed_regularity_31`.
