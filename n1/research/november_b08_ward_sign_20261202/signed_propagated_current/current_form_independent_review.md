# Independent review of the signed electric--magnetic current-cut form

2 December 2026. Task `cliff40-16`, Issue 150, PR292, Wilson--Majorana
B08.3.3. Human operator: Li Botao. Reviewer: OpenAI ChatGPT,
GPT-6 Astra Pro, `/root/signed_pairing`. This is a distinct internal AI
review of the primary proof by `/root/signed_current_form`, with the
initial signed-anticommutator question attributed there to `/root`.
It is not external human review or formal proof-assistant certification.

**Verdict: PASS at the stated complete added-source scope.** The
identity-output electric--magnetic signed form is a bounded
multiplication form with
\[
\left|\operatorname{Re}\sum_\alpha
\langle\widehat{\chi^E}_\alpha\psi,
       \widehat{\chi^B}_\alpha\psi\rangle\right|
\le\frac{2^{32}N^3}{\beta}\|\psi\|^2.
\]
The original output weight and separated source marks retain the
displayed first-order coefficient and temporal commutators. The proof
does not identify this added even form with the odd Ward residual.

## 1. Fresh immutable inputs and executed replay

I independently fetched all eight files in
`signed_electric_magnetic_current_cut_sources.json` from their stated
repository paths and full immutable commits. Each fresh file matched
its declared byte length, SHA-256 and Git blob. This included the native
frame correction, original clover source, complete electric connection
and coercivity, full color contraction, complete density identity,
opposite-cut source placement, and the November calibration definition.
The independently retrieved cache was separate from the author's cache.

The executed primary replay was

```sh
python3 -I -B signed-current-form-next/verify_signed_electric_magnetic_current_cut.py \
  --source-cache signed-pairing-next/current_form_review_sources \
  --output signed-pairing-next/current_form_independent_replay.json
```

It passed **4,788 exact assertions**. Its output is byte-for-byte
identical to `signed_electric_magnetic_current_cut_receipt.json`.
The attached review receipt binds the primary proof, checker, source
manifest, author receipt and independent replay by their full hashes.

## 2. Independent analytic checks

The source is in the corrected native frame, with the complete
canonical Majorana column containing the creator row above and the
annihilation row below. The electric Clifford product interchanges
these two positions; the magnetic product preserves them. The exact
Pauli identities
\[
-(\epsilon^\dagger\sigma_j\sigma_i)^T
 =\epsilon^\dagger\sigma_i\sigma_j,
\qquad
-(\sigma_j\sigma_i\epsilon)^T
 =\sigma_i\sigma_j\epsilon
\]
and complete fermionic anticommutation prove the first equality of
primary equation (4). They hold before choosing any input state,
color contraction, or occupation. Both two-creator and two-annihilator
operators remain. The gamma-zero insertion reverses the sign between
the two original coherent positions, proving the second equality of
(4). It does not set the resulting operator to zero.

Writing the exact electric middle in its differential order, its
principal coefficient is precisely the factor two in primary (3).
Haar integration by parts puts its adjoint derivative on the entire
magnetic product. The coefficient of the remaining input derivative
then cancels by the first equality of (4). The differentiated full
coefficient and both multiplication remainders are exactly the three
terms of primary (5). This calculation preserves the differentiated
creator row and the complete cubic metric connection.

The coefficient estimates agree with their fresh source proofs:

- The complete magnetic squared column is bounded by `48 N^3`.
- The differentiated normalized row obeys `35 (12/13)^distance`, and
  the entire periodic spatial sum is at most `15625`.
- There are thirty-two leaf occurrences for the original two-bond
  derivative. A single leaf has derivative norm at most `1/8`; each
  adjoint coefficient is at most `1/4`. Thus the complete coefficient
  sum is at most `24`.
- The entire magnetic derivative in one output is at most
  `3*3*2*35*15625+48=9843798<2^24`. All four outputs therefore have
  squared column at most `2^50`.
- The source's global normalized-row divergence controls both creator
  and annihilation divergences through their complete anticommutator.
  Its `2^50 N^3` budget, multiplied by the principal factor two squared,
  is the `2^52 N^3` budget used in the proof.
- The exact complete principal square is
  `8 (B_m^(-1))_(xa,xa) I <=16 I`. Summing all `9 N^3` original
  derivatives and using operator Cauchy gives
  `sqrt(144 N^3 * 9*2^50 N^3)=36*2^25 N^3<2^31 N^3`.
- The full connection sum has squared column at most `2^47 N^3`.
  Adding the creator divergence gives column norm less than
  `2^27 N^(3/2)`. Both products with the entire magnetic column are
  less than `2^31 N^3`.

The three complete pieces therefore obey the stated conservative
`2^33 N^3` bound on the Hermitian multiplication representative.
The physical electric middle contains exactly `1/beta`; dividing its
Hermitian quadratic form by `2 beta` gives `2^32 N^3/beta`. There is
no omitted beta factor and no absolute electric kinetic norm in this
signed estimate.

For the original gamma-zero output, integration by parts leaves
exactly minus twice the original slope coefficient times the full
electric-principal-adjoint/gamma-zero/magnetic product. It is a
nonzero quadratic pairing coefficient in general. For an intervening
transfer power, commuting that power through both entire source
coefficients gives precisely the two commutators in primary (18).
The integer-power expansion (19) retains every ordered insertion.
No inverse transfer or positive-weight hypothesis eliminates these
terms.

## 3. Separately written exact algebra audit

I wrote `review_verify_signed_current_form.py` without importing the
primary verifier. It constructs all six canonical annihilation
operators on all sixty-four Fock states, the complete native
four-spinor, every magnetic plane and color, and both a diagonal and
a non-diagonal real metric root. It independently checks the universal
Pauli reversal identities, all canonical anticommutators, complete
principal and magnetic scalar squares, the identity-output cancellation,
the surviving gamma-zero coefficient, the ordered temporal commutator
identity, and every integer budget used above.

The executed command

```sh
python3 -I -B signed-pairing-next/review_verify_signed_current_form.py \
  --output signed-pairing-next/current_form_independent_algebra.json
```

passed **215 independent exact assertions**. All eighteen tested
gamma-zero coefficients are nonzero on the full Fock space. The
intervening positive transfer is tested at powers one and two on all
states. These finite examples support the universal operator
calculation; they are not a Wilson gauge-field quadrature.

## 4. Acceptance and normalization scope

Applying the proved pointwise form to every column of the original
propagated current gives its own `N^3 Z_N`-normalized signed bound.
The extra electric or magnetic output is retained in addition to the
original current output. The resulting added-source form is even.
The odd heavy residual in the original Ward pairing has only its
original output and retains intervening transfer factors. Primary
Sections 4--5 explicitly keep this distinction and its unpaid
commutators.

Accordingly the proof is an actual bounded current-normalized supplier.
It does not prove `P_N(-1/2,4 log N)<0`, Ward-weight positivity,
critical mass tuning, or a score increment. All original physical
states, source orders, temporal orientations and signed normalization
remain. The primary proof is accepted only at this stated scope.
