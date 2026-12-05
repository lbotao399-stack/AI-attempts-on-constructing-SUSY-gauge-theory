# Distinct internal review: the gauge weight and marked overlap locality

Reviewer: ChatGPT GPT-6 Astra Pro, separate agent `/root/overlap_sources`.
Author of the reviewed calculations: ChatGPT GPT-6 Astra Pro, root agent.
Human operator: Li Botao. Date: 5 December 2026, Asia/Shanghai. Task #305.

This is a distinct-agent internal mathematical review, not an external referee
report, a Lean build, or a score decision. The reviewer authored
`source_transfer.md`; that source audit is not self-certified by this report.
The reviewed claims are those in [gauge_weight.md](gauge_weight.md) and
[marked_locality.md](marked_locality.md), with the positive-mass inverse and
fixed Pfaffian orientation in [measure_and_chiral.md](measure_and_chiral.md)
checked as dependencies of the logarithmic response formula.

Reviewed UTF-8 file snapshots, SHA-256:

| File | SHA-256 |
|---|---|
| `gauge_weight.md` | `a9a6ae89ee618ed675866a1e5916a867cd9c7c1aa22da1280ae411bb007a191b` |
| `marked_locality.md` | `e1f1de028bf3d6fcca5bed50c6770c415c8480fa0991ea67d3be9e79e71e05bc` |
| `measure_and_chiral.md` (dependency scope only) | `9055d2f9277aab8a17c63934c7b89ebc5bead1fa73cfb06267add305f9326ca0` |

## 1. Gauge weight: accepted with its stated pure-gauge scope

The exact SU(2) relation `2-Tr(U)=||1-U||_op^2` is correct. The bump has
support in the closed fundamental ball of radius `1/240`, is smooth at its
boundary, and is nonnegative. Its autocorrelation is positive at the
identity, smooth, nonnegative, central, and invariant under inversion.
The triangle estimate gives closed support in the ball of radius `1/120`.
The Hilbert-Schmidt norm on traceless color matrices gives the induced
adjoint operator estimate

\[
\|UXU^\dagger-X\|_2
\le\|U-1\|_{\rm op}\|X\|_2
   +\|X\|_2\|U^\dagger-1\|_{\rm op}
=2\|U-1\|_{\rm op}\|X\|_2.
\]

Thus the transferred donor bound is `H^2 >= 1/2` on the entire closed
support. This is the previously proved full-operator gap used at the newly
declared gauge weight; it is not a new general kernel-gap theorem.

The displayed autocorrelation Gram identity is correct with the given
order of group multiplication. The fundamental trace is positive type;
the uniformly convergent exponential series has nonnegative coefficients
for `beta >= 0`. Products preserve positive type by tensoring Gram vectors.
This proves positivity for the actual weight, without truncating its
character expansion. The character coefficient `f_j^2/d_j` is also correct
for normalized Haar measure and the ordinary unnormalized character.

### Transfer kernel and periodic trace

Gauge transformations on an edge act by
`U_e -> h_x U_e h_y^{-1}`. Simultaneous transformation of its two slice
arguments conjugates `U'_e U_e^{-1}` by `h_x`, so centrality proves that
`K` commutes with gauge averaging. The spatial plaquette multiplier also
commutes with that averaging. The stated nonnegative operator is therefore
exactly

\[
T=PMKMP=M(PK)M,
\qquad
\langle\Psi,T\Psi\rangle=\langle MP\Psi,KMP\Psi\rangle\ge0.
\]

Its gauge-averaged link kernel is

\[
(PK)(U',U)
=\int\prod_{e\ {\rm spatial}}
W_\beta\!\left(h_xU'_eh_y^{-1}U_e^{-1}\right)\,dh.
\]

This is the oriented temporal plaquette with independent temporal links
`h_x`, including the links across the periodic temporal join. Expanding
`Tr(T^{N_0})` gives one `M(U_t)^2` per slice and this kernel between
successive slices. Each spatial plaquette then has one full weight and each
temporal plaquette one full weight. There is no condition setting temporal
holonomy to one. Smoothness makes `K` trace class; boundedness of `M` and `P`
preserves this property for `T`. The square root defining `M` need not be
smooth, and no such assertion is used.

For an even temporal extent, the reflected product of gauge-invariant
multiplication words has the usual trace of an operator times its adjoint,
with the two boundary powers of the positive operator `T` split into their
positive square roots. This proves the stated gauge-only reflected-form
inequality. A nonnegative gauge-dependent Pfaffian is insufficient to
extend this argument to the coupled nonlocal overlap action. The author
explicitly retains that distinction.

### Haar identity and regularity

The closed support cap `1/120` lies strictly inside the larger open cap
`1/100`; the latter gives `H^2 > (2/5)1`. Coordinate-source Pfaffian minors
are smooth there, including backgrounds at which the physical overlap
operator has zero modes. Multiplying by the smooth supported gauge density
and extending by zero therefore gives a global smooth function on the
compact link group. Haar differentiation gives exactly the three displayed
terms. The derivative of the cutoff factor is retained, and there is no
surface measure or division by that factor.

Smooth gauge-dependent source rows also satisfy this argument. Merely
bounded measurable rows, allowed for the separate undifferentiated source
bounds, do not qualify for this differentiated Haar identity without
additional differentiability assumptions. This restriction was requested
and made explicit during review.

The primary Creutz paper
[hep-lat/0409017v2, pages 2–4](https://arxiv.org/pdf/hep-lat/0409017)
assumes analyticity near the identity. A smooth compact-support convolution
does not satisfy that assumption. The manuscript correctly retains the
resulting need to reprove any analytic gauge-weight estimate used by an RG
argument. Holomorphy of the fermion operator is a separate property.

## 2. Complex tube and marked tails: accepted after a directional correction

For any number of simultaneously varied links, the block-permutation norm
uses the largest block change, not the sum over links. The eight Wilson
hop coefficients have norm one. Thus the proposed common complex tube
indeed gives

\[
\|H(z)-H(0)\|\le8/2047<1/128,
\]
\[
\|H(z)^2-H(0)^2\|
\le26/128+1/16384=3329/16384,
\]
\[
\|1-H(z)^2/256\|
\le4189441/4194304<1023/1024.
\]

The backward hop uses the holomorphic inverse of the complexified link,
which is essential. Selfadjointness is used only at the real center of the
tube. The binomial series then converges uniformly in operator norm, with
tail `512(1023/1024)^k` and whole-operator bound `1025/2`.

The initial coordinate Cauchy argument did not by itself justify the
introduction's arbitrary-direction bound without a coordinate norm cost.
The author added a proof with one parameter per ordered direction and
radius `1/(2048r)`. At each link, ordered products of exponentials have
total parameter length at most `1/2048`; both link and inverse
perturbations obey the original bound. Cauchy then gives

\[
(2048r)^r
\le6144^r r!,
\qquad r^r/r!\le e^r<3^r.
\]

This closes the directional gap and covers noncommuting invariant
derivatives at one link as well as distinct marked links. Restoring the
actual direction norms gives their product, as claimed.

The truncations have finite hopping range no larger than the stated
`1+2k`, including winding paths measured by torus graph distance. Entries
outside that range vanish, and derivatives of a truncation with respect
to a link outside its dependence set vanish. Two fields agreeing on that
set have equal truncated entries and derivatives. The two remaining tails
give the claimed factor `1024 r! 6144^r (1023/1024)^k`. All these estimates
are for the complete overlap operator and fixed finite marking order.

## 3. One-link response: accepted at positive mass

An adjoint SU(2) generator has singular values `(s,s,0)`. A marked hop
therefore has trace norm at most `2*2=4`, using the rank-two spin
projector, and its reverse hop contributes at most four. Thus
`||nabla_e H||_1 <= 8` is independent of volume.

The symmetric resolvent integral for the sign is correct. Its differentiated
integral is absolutely trace-norm integrable because

\[
\int_{-\infty}^{\infty}\frac{dt}{1/2+t^2}=\pi\sqrt2.
\]

Including the literal overlap factor `1/2` gives
`||nabla_e D||_1 <= 4 sqrt(2)`. The actual fixed-orientation positive
Pfaffian and `||D_m^{-1}|| <= 1/min(m,1)` then give

\[
\left|\nabla_e\log\operatorname{Pf}(CD_m)\right|
\le\frac{2\sqrt2\,|1-m|}{\min(m,1)}.
\]

The factor `1/2` in the Pfaffian derivative is retained. The estimate is
neither a determinant-root replacement nor a derivative of the full gauge
density. It diverges as the mass tends to zero, as the author states.

## 4. Decision and limits

**Accepted as analytic finite-regulator results in the scope above.**
Review corrections were: the transfer-kernel TeX delimiter; the explicit
arbitrary-direction Cauchy proof and its perturbation wording; and the
smooth-source qualification in the Haar identity.

No acceptance is given here for full graded gauge–fermion reflection
positivity, an all-admissible index-divisibility theorem, massless uniform
source bounds, the interacting RG comparison, continuum universality,
supersymmetric Ward identities or physical supercharges. Finite numerical
matrix checks were not used as proofs of the uniform statements. No score
change is asserted by this review.
