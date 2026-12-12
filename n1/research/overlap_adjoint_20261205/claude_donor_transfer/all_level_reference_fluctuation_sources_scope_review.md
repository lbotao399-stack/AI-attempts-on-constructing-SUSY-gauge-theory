# Independent scope and analytic review: complete reference fluctuation sources

Date: 2026-12-12.
Proof author: ChatGPT / OpenAI, agent `/root/overlap75`.
Independent reviewer: ChatGPT GPT-6 Astra Pro, agent `/root/gate_audit75`.
Author family: OpenAI GPT. Reviewer family: OpenAI GPT.
This is a distinct AI review, not a different-model-family review, human refereeing, or formal verification.

## Decision and immutable object

**PASS for the bounded deterministic statements of the reviewed proof. No gate or grade increase.**

Reviewed document: `all_level_reference_fluctuation_sources_exact.md`.
Reviewed Git blob: `1cffe6c8dacdce58ad60634cb6e7522976c88a4c`.
Proof SHA-256: `2a86c887b4deb8a0d5a59ccf89714a467f39af73097810aac8ea8215541cb3b0`.
Base main: `154e3f550b563977d207c7684456a7356dab35a7`.
The fourteen analytic dependency blobs are unchanged from `64c71169bc8e64d511c79e6a0814c296cbf57b78`.

The review covers the complete reference fluctuation inverse, connected-support bounds, full external-source coefficient estimate, finite-torus undivided coarse polynomial, and explicitly specified ambient extension. It does not approve source-integrated induction, physical vacuum normalization, actual generated-output admission, or a change to C14, C15, C17, or C18.

The reviewer read the complete proof and the operative sections of its pinned inputs: original Definition E and Lemma B; exact complex tube and polymer proof; full interface; Majorana domain restriction; and positive-Gaussian block conventions. The Pfaffian block factorization at main, blob `864076b848d478abc98c41252b3989fdb064582a`, independently confirms the physical kernel normalization and Schur signs.

## 1. Accretivity and full inverse

Equation (2) retains both terms of the original interface. Its two unitary factors give `||X_K v|| <= ||D_b v|| + ||Q v||`. Therefore

`||D_b v||^2 + ||Q v||^2 >= (1/2) ||X_K v||^2 >= 2^-7171 ||v||^2`.

Since `Re D_b = D_b* D_b`, this proves the real accretivity of the entire `L_b = D_b + Q^T Q` without an inverse of `D_b`. The full tube perturbation is

`||L_b(x)-L_b(V)|| <= (2^1300 + 630) 2^-8500 <= 2^-7199`.

It leaves `Re L_b >= 2^-7172` and `||L_b|| <= 3`. On the infinite lattice, the same real-part bound applies to the adjoint; closed range and the zero kernel of the adjoint imply surjectivity. This establishes a genuine bounded inverse there.

## 2. Every regrouping constant

The proof may use the weaker `||L_b|| <= 4`. With `t=2^-7176`,

`||1-t L_b||^2 <= 1 - 2^-14348 <= (1 - 2^-14349)^2`.

The sharper norm 3 would give `1 - 23 * 2^-14352`, also sufficient. At `a=2^-1127`,

`||1-t L_b||_(a,rho) <= 3/2 + 2^-4874 < 2`.

The exponential bound is valid: for `0 <= a <= 1/4`, its series is at most `1+a/(1-a) <= 1+2a <= 3/2`.

For `w=2^14380`, `L=2^15520`, `d=2^-120000`, the support-ball count is at most `2^119608` and `d|B| <= 2^-392`. The complete short-support part obeys `u <= 1-2^-14350`; its grouped contribution is at most `2^(119613 - 2^30) <= 1/8`. The complete complementary contribution is at most `2^(14380 + 2^14380 - 2^14392) <= 1/8`.

Thus `q <= 1/4`, `Q <= 2^119614`, and

`Sigma <= 2 + (4/3)(1/4 + 2^133994) <= 2^134000`.

Multiplying by `t` gives the stated `2^126824` inverse-polymer bound. The support cutoff removes no term: its full complement is in the remainder. Whole-site regrouping retains all twelve coordinates, commutes with physical gauge transformations, and preserves endpoints and every link dependence. Transpose exchanges row/column budgets, so antisymmetrization does not increase them. The three kernel budgets in (16) are conservative products of these bounds and the unchanged block/charge bounds.

## 3. Source signs and complete coefficient count

The kernel (17) is the original normalized positive Gaussian. Its fine matrix is `CL_b`, and its external row in the prescribed order is `eta^T F - sqrt(3) chi^T C' Q`. Completing the full Gaussian gives the positive mean and covariance terms of (18). The exact sign control is

`integral exp(a lambda_1 lambda_2 + eta_1 lambda_1 + eta_2 lambda_2) = a - eta_1 eta_2`.

The coarse contraction subtracts the full `3 C' Q L_b^-1 Q^T` term. The only Gaussian inverse is `L_b^-1`; there is no division by `Pf(CD_b)`.

The exterior-power estimate is

`|det(F_J G F_J^T)| <= ||G||^|J| det(F_J F_J*)`.

Taking its square root proves (21), including dependent and coincident rows. For each source coefficient, (23) sums every even subset assigned to its covariance Pfaffian and every remaining mean row. No factorial is omitted: the mean exponential gives the complete product of its linear factors. The resulting norm in (24) is exterior multiplication on the entire coarse space, including every coarse monomial and external degree. Gauge-dependent rows require their explicitly stated tube supremum. A norm for the interacting physical source family is not silently assumed.

## 4. Full coarse density and explicit extensive factor

The exact lift gives `Re D'_b = 2 D_b'^* D'_b`, so `||D'_b|| <= 1/2` without requiring `D_b` or `D'_b` invertible. The full coarse skew matrix has norm at most `3/2`.

For one complete skew pair, multiplication by `1+s chi_1 chi_2` has norm `(sqrt(4+s^2)+s)/2`, exactly 2 at `s=3/2`. The one-particle states remain. The full unitary congruence and exterior tensor product retain every pair, including zero pairs, and give `2^(|I'|/2)`.

Equation (27) retains `3^(-|I'|/2)|Pf(CL_b)|` and the entire coarse Gaussian factor. Its upper bound `2^(|I|/2)(2/3)^(|I'|/2)` is explicitly extensive. This is an undivided finite-volume bound, not a gauge-integrated numerator/denominator estimate.

## 5. Material domain qualifications

The following qualifications were raised during review and are present in the reviewed blob.

- Sections 4–6 are finite thermal-torus Berezin, Pfaffian and polynomial statements. Only the operator/polymer bounds are asserted on the infinite lattice.
- The Gaussian identity applies to original real gauge profiles. Its constrained complex statement requires actual `SL(2,C)` links with prescribed inverse backward transports inside the tube. Independent forward/backward orthogonal matrices do not establish path reversal.
- General ambient matrices need not preserve Majorana skewness. Accretivity of `L_b` does not imply that the antisymmetric part of `CL_b` is invertible.
- The ambient source factor is explicitly defined. The ambient full polynomial uses `Pf(skew(CL_b))`, which may vanish; (28) does not claim an ambient physical Gaussian identity.
- At higher levels `D_b` is the specified donor reference operator. It is not identified with the recursively blocked physical operator or generated interacting density.

These qualifications are part of the approval.

## 6. Credit and remaining obligations

The quantitative connected-support inverse and complete source/coarse-polynomial bounds are a useful bounded supplier. Earlier first-step physical gaps and the algebraic Gaussian factorization remain prior inputs and earn no new credit. The final note also explicitly acknowledges the concurrently merged `b085_local_mass_insertion.md`, blob `cf87a5ca8f4c0271ce23ba1b0eaa12414444ee57`: its normalized physical Schur density and undivided insertion identity are not claimed as new.

This proof does not establish the original Theorem P physical H3 source operator/activity norm, the actual gauge conditional integral or complementary domain, all-depth source-radius transport, or a nonzero physical denominator after those integrations. Complete C15 next-input and C18 normalized-source acceptance remain unmet.

Author and reviewer are the same model family. This review can accompany bounded research integration; it does not satisfy the different-family condition for a nondefault grade.

## 7. Exact replay

The reviewer reran `python3 -I -B overlap75/check_reference_fluctuation_sources_exact.py overlap75/inputs` successfully after the final proof update. Checker Git blob: `63e17ce2dd525dab0fada48a020075aad6acb71e`; result Git blob: `61b7c2ecd1b49c0569aff91b29388dd52ed2c5e1`; replay note Git blob: `085141dc22ef8caec8ac1f3ecdcd7899a18ad2f4`.

The checker validates fifteen exact dependency blobs and the scalar budgets. Its four independent finite Grassmann fixtures compare all 64, 256, 64 and 256 output coefficients, respectively, including exact zeros, repeated rows, contacts, and singular-vacuum saturation. Wrong source-contact and mean signs, omitted fluctuation Pfaffian, and omitted kernel normalization fail the identity. The regular fixtures also reject omission of the complete coarse Gaussian. The six-factor spin/color statement is correctly labeled an exact tensor-product algebra certificate, not an enumeration of all 2^48 monomials or an actual four-dimensional gauge configuration. These finite checks supplement, and do not replace, the analytic proof reviewed above.
