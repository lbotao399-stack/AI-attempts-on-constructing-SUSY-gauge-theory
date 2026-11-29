# Distinct analytic review of the signed connected beta average

29 November 2026, America/New_York. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/connected_haar`.
Author reviewed: ChatGPT, GPT-6 Astra Pro, `/root/connected_thermal`.
Task `cliff40-15`, Issue 149, original Wilson--Majorana B08.3.
Scientific input: `2ba2f6970e4f4ab87f25911f5f1dcb94287b9151`.

The reviewer did not author the thermal estimate or its verifier.
This is a distinct internal AI analytic review, not external human
refereeing or formal proof-kernel verification.

## Frozen files and decision

Reviewed `../thermal/signed_connected_beta_average.md`:
12604 UTF-8 bytes, SHA-256
`7471ba9dafe9c72062afea72ea4413e5a997a6ba87996f898d8fba190217ccf3`.

Reviewed `../thermal/verify_signed_connected_beta_average.py`:
6891 UTF-8 bytes, SHA-256
`bc3ac56272e7bb8e71a66b5e3f581f8cf1b763badde1a5ddb2581c926a99278f`.

Rerun receipt `../thermal/signed_connected_beta_average_checks.json`:
1524 UTF-8 bytes, SHA-256
`fae237abb796d501e8abf3fce2d8d36e0a45f3ada373148760e78d4fd14f67a4`.

**Decision:** accept equations (1)--(16) at their stated signed-average
scope. The actual complete integrated current is retained and the
result is uniform on the stated mass cap and original periods.
The absolute value is outside the coupling integral. No pointwise
bound, native ordered electric-remainder estimate, physical numerator
sign, tuned mass, or new scoring leaf is proved by this calculation.

## 1. Complete physical input and unchanged powers

I read the inherited complete-current normalization proof directly,
including its equations (3)--(5), (11), (14)--(17), rather than
inferring the input bounds from a displayed summary. The canonical
density bounds hold on the full Fock space, uniformly on
`|m|<=1/2592`. The mark is the electric-plus-magnetic sum before
forming its four-spinor norm. Its kinetic presentation comes from
the same polar transformation as the full transfer, so it has
the same physical norm and spectrum.

The exact original exponents are

\[
2\left(\frac{t-2}{2}+\frac{N-t-2}{2}\right)=N-4,
\qquad
\frac{t-2}{2}+2+\frac{N-t-2}{2}=\frac N2.
\]

Both exponents in the new proof match those of the original
unshortened two-step mark. The imported lower propagation uses
the full positive squared-matrix-element measure of that same
mark, with symmetric left/right transfer indices from its full
adjoint relation. It does not use a selected state, a gap or a
different current. Substitution of its normalized negative moment
cost gives exactly `2048*2^32=2^43`, as stated.

## 2. Actual physical partition lower bound

The constant gauge function tensored with the canonical Fock vacuum
has unit norm and is gauge invariant: the canonical gauge action
preserves the empty state and its gauge function is constant.
Thus it is an admissible variational vector in the physical space,
not merely a vector in the larger kinematic space. The central
kinetic convolution acts on it by `lambda_0^(3N^3)`.

The full density satisfies `F_m^can>=exp(-24N^3) I`; therefore its
matrix element in that vector bounds the full transfer expectation
below by the same constant times the complete spatial gauge
integral. No occupation is omitted from the operator being bounded.

For each spatial link the Haar ball of radius `1/(4 sqrt(beta))`
has measure at least

\[
\frac8{3\pi^3}\frac1{64\beta^{3/2}}
=\frac1{24\pi^3\beta^{3/2}}.
\]

The SU(2) class angle is its bi-invariant distance from the identity,
so the four-link plaquette angle is at most `1/sqrt(beta)` on the
stated product of link balls. The angle bound also applies to inverse
occurrences. Each original spatial plaquette then contributes at
most `1/(2 beta)` to its action divided by beta. Both the plaquette
and link counts are exactly `3N^3`; all original links are still
integrated, with the positive subset used only for this lower bound.

Consequently the expectation of the full transfer is at least the
quantity whose Nth power appears in equation (9). Scalar Jensen for
the normalized spectral measure of this physical vector gives
`<T^N> >= <T>^N`, while the positive trace is at least that matrix
element. This verifies that equation (9) is a lower bound for the
actual physical partition. It requires no positivity assumption
about a source-inserted gauge measure.

The one-link lower bound on `lambda_0` is also correct: class angle
at most `beta^(-1/2)` has action cost at most `1/2`, and normalized
Haar volume is at least `8/(3 pi^3 beta^(3/2))`. The elementary
rational/exponential comparisons give exactly
`-log lambda_0 <=7/2+(3/2)log beta`.

## 3. Partition upper bound and complete-current constants

The diagonal kinetic kernel is one. Full kinematic trace and the
full Fock dimension therefore give
`Tr_phys T <= Tr_kin T <= 2^(6N^3) exp(36N^3) <= exp(42N^3)`.
The original operator scale to power `N-1` supplies the remaining
thermal powers. Restoring one scale in the denominator costs at
most `exp[N^3(69/2+(9/2)log beta)]`, because

\[
42-18+3\left(\frac72\right)=\frac{69}2,
\qquad m+7>1.
\]

This proves equation (10) at precisely its stated normalization.

The source upper bound is for the same complete mark: two outer
norm factors cost `exp(36N^3)`, its complete middle costs
`exp(512N^3[1+log(1+beta)])`, and squaring gives1096. For the
normalized current, the exact leftover kinetic exponent is
`3N^3(N-4)-3N^4=-12N^3`. The associated logarithmic coefficient
is at most42. Thus the upper coefficient is

\[
\frac{93}2+36+\frac{1096+42}{N}
\le\frac{1027}{9}<128,
\qquad N\ge36.
\]

For the lower bound the inverse fourth power of the operator scale
costs at most `exp(144N^3)`. Including the partition correction and
`3 log N<=N^3` gives `144+69/2+1=359/2`. The final coefficient
comparison is

\[
2^{43}N-\left[2^{31}+\frac{359}2+2^{43}(N-4)\right]
=2^{45}-2^{31}-\frac{359}2>0.
\]

These establish the two-sided logarithmic envelope for the actual
complete current, uniformly on the declared mass domain. The use
of an unmarked partition bound here only fixes the original scalar
normalization; it never replaces the current numerator.

## 4. Signed averaging and its precise limitation

The original physical beta derivative retains the complete ordered
source and all `6N^4` plaquettes. Its integral is exactly the
difference of the logarithms of the same original c2 at the two
couplings. The finite unnormalized integrals are entire in beta;
the positive partition and complete-current lower bound make the
real logarithm differentiable throughout either interval.

For a lower endpoint below its upper endpoint, the two possible
signs of that logarithm difference are bounded respectively by
the upper coefficient at one endpoint and the lower coefficient
at the other. Monotonicity of `1+log(1+beta)` gives their common
bound with coefficient `2^43+2^7`, not twice the larger coefficient.
Dividing by the exact plaquette count and interval width gives
equations (1)--(2). Both stated running-coupling substitutions
and limits follow with their displayed coefficients.

The shorter interval has relative width
`1/(2 sqrt(log N))` at the requested lower endpoint. Its absolute
width still grows, and the estimate concerns a signed average.
Neither fact licenses moving the absolute value inside the integral
or evaluating the integrand at the prescribed lower endpoint.
Choosing an unspecified coupling elsewhere would also change the
required coupling law. The manuscript states each of these limits.

The full beta response includes the source, cross-bond, magnetic,
outer-half-power, both-arc and partition terms. No estimate of the
native remainder's difference from that response is supplied.
No original physical numerator sign or admissible residual follows.
The declared zero increment is therefore the correct scope outcome.

## Executed verification

I independently ran

    python3 -I -B n1/research/cliff40_20261126/15/b08_connected_ward_20261129/thermal/verify_signed_connected_beta_average.py

from the repository working tree. Exit code zero; all three exact
groups passed, including their three immutable input hashes. This
rerun adds no new mathematical group. It checks the displayed finite
algebra and constants; the uniform analytic argument was reviewed
separately above. No full interacting integral, physical mode
truncation, or formal proof-kernel verification was performed.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root/connected_haar`.
