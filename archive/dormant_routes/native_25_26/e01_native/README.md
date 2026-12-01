# E01: complete native-original spinor mixing basis

## Claim and provenance

**Result:** the original based-plaquette regulator permits two relevant spinor
channels at engineering dimension 7/2 and fifteen independent physical
polynomials at dimension 9/2 before quotienting divergences and classical
equations. The latter space has four remaining classes after the explicitly
recorded classical relations. In particular, an anisotropic three-gluino
channel survives. Classification does not set any of these coefficients to zero.

- Task: [Issue 23](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/23), `E01-native-original-spinor-basis`.
- Route: `native_original` only; canonical milestone E01, map 1.0.0.
- Scientific and governance input: `e8387786d2f736d44f940021a288f96c44c7aaa2`.
- Unchanged criterion: [E01 at `a25ea6491ecb34f4d2ba52b31e75d47cc308b63a`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a25ea6491ecb34f4d2ba52b31e75d47cc308b63a/n1/milestones/catalog.md#e01).
- Human operator: 李博滔. AI calculation: ChatGPT / GPT-6 Astra Pro, separate derivative and cubic instances. Coordination and reconstruction: the root instance.
- [Independent scope review](../../../../coordination/reviews/e01-native-23.md): a separately attributed GPT-6 Astra Pro audit instance; this is AI review, not external human refereeing or formal verification.

The source's curvature `F`, Majorana gluino `lambda`, covariant derivative,
Clifford matrices, charge-conjugation matrix, fundamental Pauli trace and
coupling are unchanged. The existing invariant direction is `n=(1,1,1,1)`;
its squared length is four. No field or invariant direction is rescaled.

## Exact scope and complete inventory

This is the inherited **massless physical local-polynomial** classification
for the declared untwisted theory, with the algebraic auxiliary field eliminated.
Translation invariance removes
explicit coordinate dependence. Local gauge invariance expresses the physical
polynomials in curvature, gluinos and covariant derivatives. Single adjoint
traces and their iterated covariant derivatives vanish. Engineering dimensions
then leave curvature times gluino at 7/2, one derivative on either factor at
9/2, and three gluinos at 9/2. Extra curvature factors, further derivatives of
the curvature-gluino product, and higher odd gluino powers exceed this bound.
Separate factors containing a single-adjoint trace vanish as well.

The coordinate group is ordinary `S4`, including its odd permutations with
the charge-compatible spin lift. The original action does not have the extra
signed-axis symmetries of the four-corner action. The exact source law
`r_- - r_+ = 4q` in that untwisted model retains every allowed physical external-source coefficient,
including zero-mode saturation. Each Grassmann-odd breaking insertion pairs
with odd spectator gluino degree. Its axial character is `-i gamma_5`.

| Engineering dimension and sector | Exact classification | Reference |
|---|---|---|
| 7/2, curvature and one gluino | Two relevant channels, both retained unconditionally | [Derivative note, section 7](derivative_basis.md#7-lower-dimensional-terms-scope-and-reproduction) |
| 9/2, derivative on curvature | Eight equivariant tensors; two Bianchi identities | [Derivative note, sections 1–3](derivative_basis.md) |
| 9/2, derivative on gluino | Eight equivariant tensors, with the identical coefficient basis | [Derivative note, section 2](derivative_basis.md#2-eight-explicit-tensors-with-both-placements-retained) |
| 9/2, three gluinos | Two full-coordinate intertwiners before the axial projection, exactly one afterwards | [Cubic proof](cubic_basis.md) |

Thus `8 + 8 - 2 + 1 = 15` counts independent dimension-9/2 physical
polynomials before divergence or equation-of-motion quotients. The full
17-column presentation keeps the two Bianchi identities explicit.

## What the exact computations establish

The derivative-times-two-form representation has character 24 at the identity
and zero at every other `S4` conjugacy class. The odd Clifford target has
dimension eight, giving `24 * 8 / 24 = 8` intertwiners. Two explicit
determinant-minus-one minors prove independence of the eight written tensors.
All 24 coordinate permutations are checked. Using `A4` alone incorrectly
doubles the multiplicity to sixteen.

For the cubic the exact character average is `(80 + 8*(-4))/24 = 2`.
The two explicit intertwiners have opposite axial characters. The surviving
one is the source-normalized expression

\[
\operatorname{tr}\big[(\lambda^T C\gamma(n)\lambda)\gamma(n)\lambda\big].
\]

Its coefficient on the ordered Grassmann word
`lambda^1_1 lambda^2_1 lambda^3_3` is exactly `(0,0,2,2i)` in the source's
four spin components. The isotropic contraction is zero by the full Fierz
calculation. Adding an unavailable double-axis reversal would remove the
anisotropic channel: the program retains this as an explicit negative control.

Differentiating the physical action, with its existing gauge coefficient
`1/(4g^2)` and fermion coefficient `1/2`, gives the full continuum equation

\[
\nabla^\mu F_{\mu\nu}+g^2\lambda^T C\gamma_\nu\lambda=0.
\]

The derivative column 4 is therefore minus `g^2` times the cubic in this
classical quotient. Omitting the fermion force would give the wrong relation.

| Relations retained separately | Cumulative rank in 17 columns |
|---|---:|
| Two Bianchi identities | 2 |
| Add eight total divergences | 10 |
| Add two gluino-equation contractions | 12 |
| Add the dependent isotropic gauge equation | 12 |
| Add the full anisotropic gauge equation with its cubic term | 13 |

The remaining representatives are curvature-derivative columns 2, 3 and 8
and the original cubic. The matrix of thirteen independent relations followed
by these four representatives has determinant one for symbolic `g`.
Consequently `17 - 13 = 4`, with no division by the coupling. The written
character bounds exhaust the coefficient spaces of the stated identities.

## Reproduction and limitations

Run from the repository root:

```sh
python3 -I -B n1/research/team_20261124/e01_native/derivative_basis.py
python3 -I -B n1/research/team_20261124/e01_native/cubic_basis.py
python3 -I -B coordination/manage.py render
python3 -I -B coordination/manage.py check
```

The [replay receipt](replay_receipt.json) records the exact source hashes,
commands, environment, outputs and exit codes for the coordinating instance's
final scoped run. The reviewer independently ran both scientific programs.
Finite exact calculations support the written completeness proof; they do not
establish a cutoff-uniform estimate.

The two relevant channels remain possible. The four marginal quotient classes
are possible breaking directions, not established quantum anomalies. A local
renormalized insertion theorem, its controlled remainder, source contact
identities and quantum consistency must still determine their coefficients.
Classical EOM relations cannot be used to delete arbitrary physical-source
correlations. The original finite-cutoff force and reconstruction defects are
also not replaced by the displayed continuum equation.

A nonzero mass source requires its own transforming-spurion analysis. Source
derivatives, coincident-source contact counterterms, and gauge-fixed ghosts or
antifields are not being declared zero or classified by this physical basis.
E08 and E10 retain their separate local-expansion and contact obligations.

The independent review recommends **only E01/native_original: partial to
complete**, under the unchanged criterion. A pinned ledger update must generate
the score: native original 24 to 25, four-corner 26 unchanged, Wilson–Majorana
32 unchanged. The maximum-route headline and cross-route coverage both remain
32. This packet alone does not mutate the canonical assessment.

**Next estimate:** construct the actual regulator's renormalized breaking
insertion in this complete basis and bound the remainder in physical-source
correlations, retaining all six possible relevant/marginal directions until
their coefficients or consistency relations are proved.
