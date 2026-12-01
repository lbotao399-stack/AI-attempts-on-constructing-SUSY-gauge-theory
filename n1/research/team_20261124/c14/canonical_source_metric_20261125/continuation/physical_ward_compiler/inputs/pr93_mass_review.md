# Separate AI review: complete local physical mass sources

25 November 2026. Human operator: Li Botao (`lbotao399-stack`).
Reviewer: ChatGPT GPT-6 Astra Pro, delegated agent `bottleneck_audit`.
Reviewed author: `ward_research`, with the explicitly attributed
polar-factor verification contributed by the coordinating agent.
Issue #92; canonical input `8316bf4e302d1e3c734f433907e174c983628666`.

**Disposition:** accept the bounded theorem in
[`local_mass_sources.md`](../local_mass_sources.md), including its
complete local scalar-mass polynomial, mixed original-source extension,
and stated zero-free neighborhood. This review supplies no B08, C14 or
C15 completion credit. It is an internal AI mathematical review, not
external human refereeing or proof-assistant verification.

The reviewer authored `intrinsic_geometry.md` in the same packet. This
review does not assess that file, the intrinsic-covariance theorem,
their joint scientific acceptance, or the reviewer's own geometric work.

## 1. Exact identity and all field degrees

I compared the canonical density and coherent source map with the pinned
signed-mass and source-transfer inputs cited in the proof. The canonical
temporal overlap remains fixed. The spatial mass matrix changes by the
actual scalar mass while the annihilation/creation pairing factors remain
unchanged. Thus no mass-dependent hopping Jacobian is introduced by
varying the source.

For each ordered subset of mode labels, the complete coefficient is

\[
[\delta_{i_1}\cdots\delta_{i_k}]F_{m+\delta}^{\rm can}
=c_{i_1}\cdots c_{i_k}F_m^{\rm can}
                         c_{i_k}^{\dagger}\cdots c_{i_1}^{\dagger}.
\]

The two ordering signs cancel. The right side is a positive operator
on the full Fock space. The complementary-minor identity establishes
the same equality polynomially; it needs no inverse of a many-time
physical Majorana matrix. Coincident insertions must remain inside this
joint coefficient map. The author follows that rule.

There are six coherent modes at each spatial site, representing all
twelve original Majorana generators. Identifying their six scalar shifts
gives `binom(6,k_y)` choices at degree `k_y`. At degree six the local
Majorana source is fully saturated. A zero background Pfaffian does not
remove that coefficient.

## 2. The operator-order bound

The polar-factor calculation after equation (6) directly verifies the
half-conjugated Gram matrix. In the source notation,

\[
F_m^{\rm can}=EGE^{\dagger},\qquad
U=(F_m^{\rm can})^{-1/2}EG^{1/2}
\]

is unitary; every annihilator commutes with the annihilation-only pairing
factor `E`. Consequently the half-conjugated annihilators are unitarily
equivalent to the rows `B_m^{-1/2}c`. This proves their Gram matrix is
`B_m^{-1}` while retaining arbitrary pairing.

Their mutual annihilator anticommutators vanish. Orthogonalizing an
ordered list therefore bounds its squared product norm by its complete
principal Gram determinant. The physical compact-link inequality
`B_m >= (1+m)1` then proves the coefficient order bound in equation (8).
The independent Cauchy--Binet proof is also valid: positive coefficients
in the complementary exterior matrix survive the fixed pairing
congruence. Neither argument discards occupied states or replaces a
Majorana field by a determinant of a different flavor content.

## 3. Time ordering and the physical denominator

For site-dependent slice masses, the ordered kernel trace in equation
(10) retains every slice multiplication and gauge convolution. Adjacent
square roots of the same convolution combine exactly; cyclicity closes
the thermal trace. This is an identity for noncommuting slice factors,
not an inference from equality of their individual spectra.

The six-mode scalar-site sums are gauge invariant. They must be formed
before invoking the physical Gauss projection; the proof does so. Every
factor of the final trace preserves the same physical Hilbert space as
the denominator. Temporal holonomies and the antiperiodic fermion seam
are those of the existing transfer construction.

From the one-slice order bound, a coefficient has the factorization
`T_t^[k]=T^(1/2) C_t T^(1/2)` with `0<=C_t<=c_t`. The quadratic-form
construction on the range of `T^(1/2)` is sufficient; a bounded inverse
of `T` is not needed. Schatten Hölder then applies to the complete word
and gives exactly `Tr_physical T^(N_t)` as its denominator factor.
No absolute-Pfaffian comparison or enlarged charged-sector trace enters.

The bound is an absolute bound. A word of three positive noncommuting
operators need not have a nonnegative real trace. The reviewed text
explicitly preserves that distinction. The separate complex check below
has such a trace equal to `1+i`.

The same fixed-mass density-centered transfer correctly handles the mixed
fermionic source map. At a coincident time the middle density is replaced
by its complete mass coefficient and is then sandwiched between the
original annihilation and creation factors. Its normalized middle factor
has norm at most `c_t`. This proves the product of the original complete
source estimate and the new mass coefficient estimate, including contact
terms. It does not presume that a source insertion commutes with the
kinetic convolution.

## 4. Accepted bounds and their exact limits

I accept equations (13)--(20) on their stated physical source algebra.
For arbitrary finitely many marked lattice sites and all mass degrees,

\[
\left|[\prod_y\delta_y^{k_y}]\frac{Z(m+\delta)}{Z(m)}\right|
\le\prod_y{6\choose k_y}(1+m)^{-k_y},
\]

and complete weighted summation is bounded by

\[
\prod_y\left(1+\frac{r_y}{1+m}\right)^6.
\]

These are physical same-denominator statements, valid for real `m>-1`
before polynomial continuation in the local complex shifts. The
strict product bound below two gives the claimed zero-free neighborhood
by the triangle inequality. The mixed fermionic extension uses exactly
the previously established slice/projective physical-source seminorm;
it does not expand that algebra to arbitrary joint spacetime gauge
spectators.

The bounds are independent of ambient volume and separation at fixed
number of marked sites, but depend on that number and the full degree.
For a uniform source at `V` spacetime sites the envelope is
`(1+r/(1+m))^(6V)`. The first derivative bound therefore has its actual
`6V/(1+m)` factor. For a physical scalar source with
`delta_y=a j(ay)`, the displayed absolute envelope retains the factor
`a^(-3)` after the four-dimensional lattice sum. Those losses are
explicitly kept in the proof.

The theorem supplies no renormalized scalar-composite bound, uniform
mass-Ward denominator, identification of a critical trajectory, arbitrary
spacetime spectator bound, or prescribed-terminal conditional source
norm. It cannot be substituted for the complete B08/C14/C15 acceptance
statements.

## 5. Executed independent checks

From the repository root I executed:

```sh
python -I -B n1/research/intrinsic_covariance_20261125/verify_local_mass_sources.py
python -I -B n1/research/intrinsic_covariance_20261125/reviews/verify_mass_source_complex.py
```

The author's exact rational replay passed all of its declared checks:

- Complete 64-dimensional Fock space of six coherent modes; all twelve
  original Grassmann generators are represented in that specimen.
- 72 canonical anticommutation matrix identities; 64 positive
  Cauchy--Binet coefficients with 247 rank-one terms; all 64 shifted
  coefficients and all 64 source coefficients.
- All seven scalar degrees, including saturation; 448 nonnegative
  binomial budget weights; 384 coincident bilinear/mass coefficient
  identities; five noncommuting three-time word bounds.
- Its explicit three-positive-factor counterexample has trace `-1`.

For an independent transpose/adjoint audit I wrote and executed the
second checker. Its **separate three-mode algebraic specimen** uses a
non-real positive Hermitian one-particle matrix and a non-real skew
pairing that does not commute with it. On its complete eight-dimensional
Fock space, all eight mass-source coefficients and nine exact
inverse-conjugation CAR identities passed. The positive-factor trace
`1+i` passed exactly. This smaller specimen checks the complex
conventions; it does not replace the author's complete physical-site
test or claim to be a lattice gauge measure.

The [independent certificate](mass_source_complex_certificate.json)
records exact arithmetic, script hash, and the reviewed proof hash.
The proof hash at this review is
`64878b8b104f2fb50bb86ee2108def0a451ca90deca360361dc779c6c8ca8119`.
These executions verify finite identities only. Analytic uniformity is
supplied by the complete operator inequalities and original physical
transfer/source inputs reviewed above.
