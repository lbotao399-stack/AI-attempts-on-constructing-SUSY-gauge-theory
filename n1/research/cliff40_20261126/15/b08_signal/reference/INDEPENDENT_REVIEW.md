# Review of the complete reference mass response

26 November 2026, America/Los_Angeles. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, coordinating `/root`.
Author reviewed: `/root/b08_reference_response`.

**Decision: accepted for the stated complete reference theorems. B08
remains open; the accepted Wilson score remains 40.** This is an internal
AI review, not external human refereeing or proof-assistant certification.
The reviewer authored the imported earlier all-period determinant margin
and independently recomputed the nearest-pole residues during this turn.
The new complete mass-convolution proof was written by the named author.
Those relationships are disclosed rather than represented as a blind review.

## Analytic checks

1. At every time, including the coincident contact, the full four-spinor
   inverse has norm at most `b^(-1) exp(-omega_f min(u,N-u))`. The Clifford
   numerator has squared modulus `sinh(omega_f)^2 I`. At zero mass and zero
   spatial momentum its limiting values are `I/2` at the contact and
   `gamma_0/2` elsewhere; no singular energy division is required.
2. The mass derivative is the complete antiperiodic convolution, with
   coefficient `(-1)^n Y^(n+1)`. The weighted supremum bound is two and the
   weighted sum is at most `2N`. At coefficient radius `1/(4N)` the complete
   geometric sum is four. The seam signs are retained before taking norms.
3. I independently recomputed the three centered-difference contact terms:
   `U(1) gamma_0`, `(gamma_0-I)/(4b)`, and `-(gamma_0+I)/(4b)` at `0,1,N-1`.
   Their weighted sum is less than ten. Their positive mass orders sum to
   exactly the bound `10/N`; omitting them would invalidate the differentiated
   signal estimate even when the measured separation is outside their support.
4. The discrete product rule retains adjacent averages of both factors.
   All thirty-six curvature-plane pairs, all four spinor coordinates and
   the three-color trace are priced. The four contraction constants are
   `20736`, `82944`, `145152`, and `362880`. The complete spatial shells give
   `10680` and `210480`; none of these bounds selects a momentum mode.
5. The spatial-zero covariance retains all three electric and all three
   magnetic planes with absolute covariance sum `9/N`. Its contributions
   are `144/N^4` and `[360+288N abs(log(1+m))]/N^5` times the displayed
   exponential. The rounded constants in (3)--(5) exceed the computed
   integers. The determinant bound uses both products and all Taylor orders.
6. The relative bound (31a) divides the new first coefficient by the
   previously proved positive reference margin. Its scalar coefficient is
   `12*10^24/1152=10^24/96`; the exponent in `N abs(log(1+m))` is `2/3`.
   Uniformity is restricted to bounded `N abs(m)` within the signed cap.
7. The Wilson-symbol modulus identity places the nearest mass poles at
   `exp(plus or minus i*pi/N)-1`, with strictly larger modulus at every
   nonzero spatial momentum. Direct finite-power residues give the six
   full channel residues in (38), the nonzero determinant double coefficient
   `144 sqrt(3) sin(pi/N)/N^10`, and the Ward-numerator double coefficient
   `144 i sqrt(3) sin(pi/N)^2/N^10`. Their ratio is the stated removable
   value. The analytic nonzero-spatial terms can contribute only simple
   poles to the products and cannot change these double coefficients.

## Scope and replay

The compact reference identification comes from the pinned central
logarithmic-residue theorem, including its full flat-holonomy integral.
There is no claim that the weak-coupling identification or its derivatives
are uniform along the interacting logarithmic coupling trajectory.
The current poles are not promoted to Ward-ratio poles; their exact
cancellation is proved. No separate physical-partition lower bound is
introduced. Original bare RC and fixed-output RC' remain distinct.

I ran:

```sh
python3 -I -B verify_reference_mass_jets.py --check
```

The read-only replay passed all **797 exact checks** on Python 3.12.14,
SymPy 1.14.0. I inspected the verifier, including the auxiliary
nonzero-spatial angle fixture: it is explicitly an algebra fixture and
is not represented as an allowed original momentum or mass. The two
spatial-zero fixtures use the original lattice data. Finite checks verify
the stated algebra; the all-period and all-order estimates are the written
analytic argument.

| File | SHA-256 reviewed |
|---|---|
| `reference_mass_jets.md` | `658963b817d21a49384f8fae78bd546b55cef484e7e3cc40c3a74543c803926e` |
| `verify_reference_mass_jets.py` | `2e41f81b5dc35148871287c1e02df0041d77fe2ff2ac64c8ac0f0d9c17f85032` |
| `source_registry.json` | `379c67152a90dc95d7a821a63e3f047ad40c4253a52328e3305ed333bfa0af62` |

No blocking defect remains in these bounded claims. The actual interacting
source comparison, determinant margin, endpoint signs, physical slope and
trajectory-domain control remain unproved.
