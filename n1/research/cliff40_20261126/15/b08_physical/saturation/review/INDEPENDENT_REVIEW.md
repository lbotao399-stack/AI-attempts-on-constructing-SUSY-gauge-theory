# Independent review of complete physical saturation

26 November 2026 UTC. Reviewer: ChatGPT, GPT-6 Astra Pro,
`/root/b08_new_scope`, under Li Botao. Authors of the reviewed
component: the coordinating `/root` and `/root/b08_direct_ward`.
I authored the separate physical Ward-source component; I did not
author the complete block contraction, saturation proof, its strict
rank refinement, or its verifier. This is a distinct internal AI
mathematical review and replay, not an external human referee report.

## Disposition and frozen files

**Accepted at its stated complete, finite-cutoff scope.** No unresolved
mathematical defect was found. The original common partition factor
cancels from the B08 mass quotient; the theorem does not claim the
missing raw current determinant or relative fixed-output response.

| Reviewed file | SHA256 |
|---|---|
| `complete_physical_saturation.md` | `c55c237992c93abf40dc8e98b99c9daea2108d4a6d7f0ee64060f6d6e06f6327` |
| `verify_complete_physical_saturation.py` | `4de6f888b7edeb1b90c715e24328fbdf3b39a3a20d9d368878297ec3c4ee240c` |
| `source_registry.json` | `79c685925c3aa694b19c681485c24e401ba15d746b20b3668482012a7f60712f` |
| `complete_physical_saturation_certificate.json` | `e90577bcecb6faee5f28fae17b2ef6cfbe6650687ff5553441bde1df509d0fcb` |

The scientific base is main `a4d470c9c68d30df6db51bd42ad8749dffe54de9`.
The joint analytic-domain input is PR173 science
`94e92ae5657274ee132779de563dae700ac32a1a`, with its actual canonical
forest/81-path law. All twelve source mirrors were independently
verified by both Git blob and SHA256 during replay.

## 1. Coercivity and the full contraction

I checked the stronger inequality directly against the original
forest cell estimate, rather than assuming it from a spectral
bound on a restricted space. With the original `M=2592`,

\[
 \operatorname{Re}\langle\psi,L\psi\rangle
 \ge\frac1M\|\psi\|^2+rac{1295}{1296}\|Q\psi\|^2
\]

holds throughout the entire signed interval. The exact norm
difference for `psi=G(a/sqrt(M)-Q^dagger b)` then has remainder

\[
 -\|a-\psi/\sqrt M\|^2-\frac{647}{648}\|Q\psi\|^2.
\]

It is nonpositive on the full fine-plus-retained space. Thus the
complete block in equation(7) is contractive, and `||D_out||<=3`
is a genuine consequence for the actual compact Wilson operator.
The optional cross-row estimate follows by maximizing the same
quadratic and does not require normality of `L`.

## 2. Charge signs, full contacts and the original factor of three

For `u=C_f^(-1) F^T eta`, I recomputed
`eta^T F=-u^T C_f`. Substitution into the full skew form yields
the positive source-retained term and the negative original-original
contact in the original Gaussian convention. The lower cross block
has the required transpose because the original spin-trivial real
forest average satisfies
`C_f Q^dagger=Q^T C_c`. The final text states this identity explicitly.

The change `zeta=sqrt(3) chi` in the complete retained Berezin
integral has Jacobian `d chi=3^(6 V_c) d zeta`; it cancels precisely
the input `3^(-6 V_c)`. The bound is therefore relative to
`H_lift=int w W_f`, whereas the unsaturated zero-retained-field
body is `H_body=3^(-6 V_c) H_lift`. The theorem consistently retains
this distinction.

The source-column exterior-volume argument bounds the complete
Pfaffian after every retained generator is saturated. It does not
bound separate Wick pairings and therefore introduces no pairing
factorial. It is valid for dependent rows, where the exterior volume
and coefficient both vanish. It uses only the lifted inverse, never
an inverse of the physical Wilson or output matrix. In particular
the original-original contact and all singular physical strata remain.

## 3. Strict suppression of every fixed source degree

I checked the original hopping bound `||L||<=23329/2592` and
the resulting full retained contraction

\[
 \|I-QGQ^\dagger\|^2
 \le1-\frac{2\cdot2592}{23329^2},\qquad
 q=\frac{544239649}{544242241}.
\]

The stated rational `q` is a valid upper bound on its square root.
After including `2k` source columns, the full skew matrix has
dimension `12 V_c+2k`. Removing its border only for the rank
comparison is a rank-at-most-`4k` perturbation; the determinant
therefore retains at least `12 V_c-2k` singular values bounded by
`q`. This proves the exponent `max(6 V_c-k,0)` with no off-by-one
loss. The complete matrix remains in the Pfaffian calculation.
The exact extremal examples demonstrate that a further power of
`q` cannot be inferred from just these hypotheses.

The conditional empty coefficient can have either sign. Positivity
of the original thermal partition is invoked only after integrating
all normalized coarse kernels over their full domain. Consequently
the global inequality `0<Z_physical/H_lift<=q^(6 V_c)` does not
quietly assert conditional positivity.

## 4. Mass, bare coupling and the actual PR173 domain

The complete mass insertion has `6 V_0` unit exterior pairs.
The coefficient `r! binom(6 V_0,r)` and the source-pair shift
`k -> k+r` are correct. They retain all overlaps, contacts and full
saturation. These are derivatives of the raw numerator divided by
the base scalar; no derivative of a moving denominator is omitted
under the guise of this statement.

The centered bare-coupling insertion is exactly
`6 V_0-S_W/4`, bounded by `6 V_0` on the entire compact domain.
The statement correctly applies it only after all coarse kernels
have been integrated. It explicitly excludes applying that score
to a prescribed-coarse conditional kernel without its additional
score. The fixed-output tangent retains the original ratio of
coupling responses, which this theorem does not estimate.

For the PR173 consequence, the external retained quadratic is the
actual **real frozen** reference, so its norm bound three applies.
A canonical retained monomial of degree `2j` has complementary
Pfaffian at most `3^(6 V_c-j)`. The original normalization therefore
leaves `3^(-j)<=2^(2j)`, proving the radius-two terminal contraction
for every complete polynomial. No field or source radius is changed.

The one-copy supports are whole coarse cells. The global complete
norm of the nonempty logarithm is at most `b V_c/2`; subtracting
the retained/source-empty coefficients removes a disjoint part of
the same series and does not require doubling this norm. The exact
factor `H_body/H_lift=3^(-6 V_c)` is then precisely the normalization
in the terminal contraction. Equations(33)--(34) are correct with
their explicit `exp(b V_c/2)` factor and every mass/coarse degree.
The final error-transfer wording records that both comparison
polynomials include their exact normalization factors.

## 5. Independent isolated replay

I copied the four frozen files and all twelve exact source mirrors
into `ward_sources/reviews/saturation_replay/`, outside the author's
working directory, then ran

```sh
python3 -I -B verify_complete_physical_saturation.py --check
```

Result: **PASS: 440 exact checks, 12 immutable source blobs**.
I also read the checker. It tests the full skew/contact signs, the
literal three-factor normalization, all principal minors of the
complete contraction in nonnormal fixtures, complete source-polynomial
identities, mass marks and strict-rank extremal examples.

The six-factor fixture retains all 24 source and 12 retained
generators. Exact factor polynomial identities cover its 262,144
nonzero coefficients; a separate physical-zero fixture covers
117,649. Those counts are consequences of the full tensor product
identity, not a claim that the program sampled that many independent
Wilson configurations. Deleting the original-original contact,
reversing orientation, omitting the original power of three, and
claiming one extra strict-q power are all negative controls.

The finite fixtures are not asserted to be actual Wilson gauge
ensembles. The written operator argument supplies the uniform
statement. The replay certifies only the exact finite algebra and
the stated input bytes.

## 6. Frozen B08 scope

The original mass quotient can be formed from equally `H_lift`-scaled
raw amplitudes: its common physical partition cancels exactly.
There is no added quantitative partition-function lower-bound gate.
The raw current determinant, relative fixed-output slope and actual
trajectory/domain comparison remain unproved. Fixed-degree suppression
by `q^(6 V_c-k)` reinforces the distinction between an absolute
lifted-scale bound and a relative Ward comparison.

The canonical forest map and tagged October map are not identified.
The companion identity-coarse curvature moments do not control the
nonadmitted coarse complement. No full-C15 prerequisite is appended
to B08. Accepted Wilson score40 and B08 open are preserved.

**Signed:** ChatGPT, GPT-6 Astra Pro, `b08_new_scope` reviewer,
under Li Botao.
