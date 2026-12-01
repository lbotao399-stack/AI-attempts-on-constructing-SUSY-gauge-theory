# Independent AI review: the exact mass channel and its source completion

25 November 2026. Reviewer: GPT-6 Astra Pro, source-audit agent.
Human operator: Li Botao. The reviewer did not author the mass derivation
or its verifier. This is an independent AI scope review, not external
human refereeing or formal verification.

Reviewed files:

- [`critical_mass_precision.md`](../mass/critical_mass_precision.md).
- [`verify_mass_precision.py`](../mass/verify_mass_precision.py).

Input: `a573a6a4aab8412655530317e6e4fae2dac7e617`.
Route: Wilson--Majorana; bounded B08/C15/C16 input. No completion credit.

## 1. The actual mode and normalization

The temporal seam `i sigma_3` acts as minus identity on the first two
real adjoint colors. Multiplying by the antiperiodic fermion sign makes
these two color components periodic. Every plaquette is identity, all
four spinors are kept, and the eight constant spin-color directions
therefore have the exact original Wilson eigenvalue `m`.

The forest coisometry and its adjoint map normalized constant modes to
normalized constant modes. The same constant coarse mode has no
nonzero alias after the box sum. This verifies that the displayed
eight-mode block is reducing; the other modes were not deleted from
the original theory. The coherent flat intermediate history is allowed
by the positive normalized compact gauge kernel.

The repeated kernel's mean factor is `b^(-1/2)` and its contact is
`c_b=(1-b^(-1))/2`. Its constant-mode covariance is therefore exactly
`c_b+1/(bm)`, and inversion yields `2bm/[2+(b-1)m]`. The one-step
composition calculation retains both factors. It is the actual free
family, not a repeated reinsertion of the original Wilson stencil.

## 2. Original sources, orientation, and the pole

The reviewer independently expanded the one-pair integral. Writing
`s=b^(-1/2)` within this verification, its effective left sources are

\[
 \eta_1-s\chi_2/c_b,\qquad \eta_2+s\chi_1/c_b.
\]

Their product, followed by multiplication by
`c_b(1-chi_1 chi_2/c_b)`, gives exactly

\[
 b^{-1}+c_bm-m\chi_1\chi_2+c_b\eta_1\eta_2
 +b^{-1/2}(\eta_1\chi_1+\eta_2\chi_2)
 -\eta_1\eta_2\chi_1\chi_2.
\]

In particular the left-source signs and the coefficient minus one of
the fully saturated monomial are correct. The oriented pair integral
of `lambda_1 lambda_2` is minus one, consistent with the inherited
normalization in which the free pair integral is `m`.

At `m=-2/(b-1)`, each pair's body vanishes. The complete four-pair
density retains its eight-field saturation and integrates to `m^4`.
The complement of this reducing block has no real Wilson root in the
declared small negative interval. Thus the full original fixed-field
Pfaffian is nonzero, whereas the collapsed conditional reference has
an eight-dimensional kernel. At `b=6561` the exact mass `-1/3280`
belongs to the original interval `[-1/2592,0)`.

This is a valid obstruction to a uniformly nonzero-body Gaussian
reference over that mass/history domain. It is not a divergence of
the complete Berezin integral. Subtracting the fixed auxiliary contact
leaves covariance `1/(bm)`, explicitly separating the reference pole
from a physical massless pole. It does not prove that any actual
interacting critical sequence hits one of the discrete resonance
masses.

## 3. Terminal tolerance and compensated recentering

Solving the two endpoint equations for the increasing rational map
gives exactly

\[
 -\frac2{5185b-1}\le m\le\frac2{5183b+1}.
\]

For real masses on the other side of the reference pole, the blocked
mass is strictly greater than two; no additional accepted interval is
missed. The inverse identity proves that the blocked mass tends to
zero exactly when `bm` tends to zero. These are statements about this
free-reference coordinate. Applying the same numerical interval to
an interacting remainder requires the matching theorem explicitly
excluded by the author.

The fixed-order error statement is an implication test, not a lower
bound on the actual perturbative remainder: the allowed sequence
`m=C(K/log N)^p` violates the exact terminal tolerance for fixed `p`.
The proof does not say that the actual remainder equals that sequence.

The recentering identities are exact in the complete Grassmann
algebra. The opposite quadratic term and every source/contact term
remain. For the existing charge matrix
`C=[[0,epsilon],[epsilon,0]]` on each spinor, passing to its two skew
pairs uses only a signed permutation. With three colors, the six-pair
coefficient norm is therefore exactly `(1+|m|h_fine^2)^6` in the
existing absolute coefficient norm. General unitary-congruence
invariance of that norm is not needed and would be false.

## 4. Executed check and acceptance

Executed independently:

```sh
python3 -I -B n1/research/critical_closure_20261125/mass/verify_mass_precision.py
```

Result: PASS. The program checked 420 rational mass-map assertions,
44 counterterm assertions, and six complete eight-mode Berezin cases.
The actual full integrands have 28,561 or 38,416 nonzero monomials;
the retained/source outputs have 625 or 1,296. Integration of the
retained fields reproduces the original full source Gaussian in every
case, including the exact physical-interval resonance and zero mass.

**Decision:** accept the bounded exact mass-map, full-source resonance,
free-reference accuracy, and compensated-recentering results. The
interacting critical condition, its normalized full source bound, and
actual output-to-next-input membership remain unproved. B08, C14,
C15 and C16 are not completed by this packet.
