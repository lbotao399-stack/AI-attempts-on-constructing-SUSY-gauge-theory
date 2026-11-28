# Independent review of the complete cubic source and exact real derivative bounds

28 November 2026. Human operator: Li Botao. Reviewer: ChatGPT,
GPT-6 Astra Pro, `/root/acceptance_audit`. Source/table author:
`/root/integrated_tuning`. Rational-covariance and real-bound author:
`/root`. Scientific input:
`db0a458c9ade46752a5707064ee9f1e0166d0bdb`.

**Decision.** Accept the complete original-source identities and the
strict real bounds on the stated fourth generator derivatives at the
two flat fields, for N=36 and both cap endpoints. These quantities are
not the original integrated numerator or determinant. No B08.3 leaf is
discharged by this calculation.

The final source and certificate hashes are pinned in
`independent_review_receipt.json`. This reviewer did not author either
the complete original table or the real rational bounds.

## 1. Full source and generator calculation

Each original plaquette leaf has four distinct links at the stated
period. The fundamental Casimir is 3/4 on each, so the complete link
Laplacian of every clover curvature is exactly minus3 times that
curvature. This keeps every clover leaf and both orientations.

The original sink and probe supports are separated by more than one
time layer, including every centered-difference insertion and the
original temporal seam. Their values and first link derivatives vanish
at the flat field. The first weighted-generator derivative also
vanishes. In its second derivative, the only surviving gauge-drift
contraction would join the gauge-action Hessian to a Hessian containing
one sink link and one probe link. The former is supported within one
plaquette, so this contribution vanishes for the actual separated
supports.

The remaining second generator derivative has exactly eight placements
of one curvature derivative and one fermion-action derivative at each
of the two distinct source links. The Wilson matrix contains no mixed
derivative in distinct links. Both action factors contribute minus one
half, yielding the overall coefficient

\[
8\left(-\frac12\right)^2=2.
\]

The differentiated source and its two quadratic action factors keep
their original Grassmann order. The quadratic factors are even, so
moving them to form the two complete cubic rows changes no sign.

The four base-incident link terms cancel only after summing all original
clover leaves. Eight off-base terms per plane remain, giving 48 link
terms for the full chi row. The temporal mixing row uses 24. All four
spinor outputs, all three colors, all 33 supporting sites, and the full
Wilson endpoint blocks are retained.

The original adjoint convention and Wilson derivative give
\(-\operatorname{ad}(T_a)_{bc}=\epsilon_{abc}\). Three distinct
colors occur in each cubic monomial, so every within-row Gaussian pair
vanishes. For a permutation of the three cross pairs, the Wick sign is
minus its permutation sign, while the two complete color epsilons sum
to 6 times that sign. Their product is exactly minus 6 for each of all
six cross pairings. This verifies the global contraction sign without
selecting a color or spinor.

## 2. Complete exported table and distinct direct replay

The production table uses the complete Gaussian-integer spin algebra,
with all imaginary parts verified to vanish. Its common denominator 16
is the product of the two clover incidence denominators 4. All 48 squared
edge pairs occur in the shared table construction. Separating the two
left-source kinds gives 2304 chi–chi pairs and 1152 temporal-mixing–chi
pairs. These are 3456 source-kind pairs in the independent direct replay.

The collection by common spatial translation, commuting scalar-factor
permutation, and all 48 signed spatial coordinate permutations is
legitimate for the complete flat covariance. Each spatial gamma
coefficient transforms with its vector sign. No temporal grouping is
used. The collected 5027 products retain the full original spatial sum.

The independent checker in this directory contracts the left cubic
tensor directly through three successive complete covariance matrices.
It does not use the author's closed trace formulas or right-source
contraction routine. It separately sums the full color signs and all
six Wick pairings.

For the complete N=3 thermal lattice, the replay includes every one of
the 81 Fourier labels, 972 fermion coordinates, and 27 spatial sinks. The
original temporal seam is retained. All 891 scalar/vector/bivector
inverse residual entries vanish over the certified prime 100000081.
Direct contraction and the exported table give the identical four
readouts

\[
(40448257,\ 50309010,\ 69656223,\ 81307063)
\pmod {100000081}.
\]

This is an independent finite consistency check of the complete table
algebra. It does not claim the separated-generator support identity at
N=3. The all-period table equality also uses the exact algebraic
collection argument above; the finite replay alone is not substituted
for that argument.

The author N=36 modular certificates retain all 1,679,616 Fourier labels
and 20,155,392 original fermion coordinates at each signed endpoint.
Their modular nonzero results prove nonvanishing of the corresponding
rational quantities, with no inference of an ordered real sign. The
full real calculation is reviewed separately below.

## 3. Complete rational inverse and error bound

In the entire Clifford product of the flat Wilson matrix with its
adjoint, the same-direction double shifts cancel. The remaining scalar
operator is exactly the author's equation (1), with all six mixed
direction pairs and all original boundary signs.

Every temporal Fourier sine at the original even period 36 obeys
\(|\sin((2k_0+1)\pi/36)|\ge1/18\). The full singular gap is
therefore at least 1/18 for every real mass. This is a flat-field
statement, not a claim about a generic gauge field.

The rational inverse candidate is the entire Wilson adjoint times the
rational scalar witness. Flat normality and the full Clifford identity
make its residual scalar in the complete four-spinor space. If the
maximum scalar residual is the certificate's exact rational value,
the norm of every full residual column is at most 36 squared times
that value. Multiplication by the true inverse contributes at most 18.
This proves the full block error used by the author.

Normalized trace against the identity or any unitary gamma matrix
cannot exceed that full block operator norm. Hence each of all five
Clifford coefficient errors obeys the same bound. The three identical
color blocks introduce no extra factor in this operator norm.

The two exact errors are

\[
\frac{156461009}{98001321673230277477451886940349244899328},
\qquad
\frac{142399777}{98001321673230277477451886940349244899328},
\]

for the positive and negative endpoints, respectively. Each is less
than \(2^{-108}\). The floating Fourier solve proposes the witness
only. The integer residual on every site and the proved full gap
constitute the certificate.

The distinct ward_mass review replayed both full rational residuals.
This acceptance review analytically checks the Clifford identity,
normality, column norm, and coefficient extraction argument; it does
not claim a second full-volume residual replay of its own.

## 4. Full real spatial sum and normalization

Each table product is summed over all 46656 spatial sites at each of
the original times 11,12,13. The covariance coefficient denominator is
\(2592\,2^{129}\), so the complete cubic readout denominator is
16 times its cube. Multiplication and accumulation of the proposed
integer coefficients use Python integers.

The error envelope is the product of the three slice maxima increased
by their common error, minus the product of the unchanged maxima.
Its expansion includes all linear, quadratic and cubic error terms.
Multiplying by the absolute source coefficient and all sites is valid
without cancellation. The exact true covariance has the spatial
symmetry used in the table; the proposed rational witness need not
have that symmetry for this uniform representative-wise error bound
to apply.

The second one-history generator derivative is 2 times the complete
cubic correlation times the original flat Pfaffian. The original
centered derivative cancels that factor 2 in the mixing and
supercurrent readouts. The exact full-spinor identity
\(S_0+2T_0=\gamma_0\chi\) swaps the two chi readouts. At the
common flat derivative values, the two minus 2 mixing contributions
cancel in the numerator before interval multiplication. This does
not assert a pointwise cancellation for arbitrary distinct gauge
histories.

At fourth generator order, both histories must receive two generators;
all lower distributions vanish. The exact coefficient is 6. The two
histories remain independent. The original nonzero real flat Pfaffian
has positive square, so division by that square preserves the real
sign at this fixed field.

The resulting strict rational intervals are

| Original mass | Fourth numerator derivative divided by the flat Pfaffian squared | Fourth determinant derivative divided by the flat Pfaffian squared |
|---|---|---|
| \(-1/2592\) | \((24145889413382475203,24145889413382475205)/2^{128}\) | \((57657668507227497793242,57657668507227497793244)/2^{128}\) |
| \(+1/2592\) | \((64615512845141656216,64615512845141656218)/2^{128}\) | \((57472798467163025326219,57472798467163025326221)/2^{128}\) |

Both numerator intervals and both determinant intervals are strictly
positive. The ratios of derivatives lie respectively in

\[
\frac{(1798647,1798648)}{2^{32}},
\qquad
\frac{(4828745,4828746)}{2^{32}}.
\]

These are ratios of flat-field generator derivatives. They are not
values of the original physical mass functional.

The review replay here reconstructed all 24 complete cubic readout
intervals and all six final strict dyadic intervals, including every
original normalization, from the pinned stored witness sums and error
totals. It passed. It did not recompute the large spatial integer sums
or their error totals from the witness arrays. The distinct source
author's review separately recomputed all error totals and checked all
24 stored sums modulo 2147483647; that modular replay is a consistency
check, not an arbitrary-integer equality theorem. These limitations
are explicit in the receipts.

## 5. Exact remaining physical obstruction

Every total weighted-generator derivative integrates to zero with
the original weighted Haar measure. A positive fourth derivative at
the identity pair therefore does not orient the integral of the
original numerator polynomial. The result supplies a nonzero term
in a possible divergence correction; no such correction has been
proved positive on the entire original field space, and no signed
bound on its complement has been proved.

The original four-history residual still requires four independent
full histories. Its first possible flat generator order is 8, with
coefficient 2520. Its local derivative does not provide the required
strict integrated residual. The current result also has no uniform
control in N at one fixed positive running-coupling constant.

The two endpoint numerator derivatives have the same real sign.
Neither endpoint integrated-sign leaf nor the original residual
construction leaf is accepted. The score remains 40.42.
