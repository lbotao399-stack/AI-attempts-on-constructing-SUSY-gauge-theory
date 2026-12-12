# R176: literal E14 clover motion in the original Wilson soft eigenspaces

D06 Issue #300 / evidence PR #303, operator Renko6626, native Dot Astra.
Original adjoint Wilson–Majorana, spatial P and temporal AP. Parent
`95064edbd321f109bf836107f42591346560d976`; live main
`55730963e6a2ea757c40539c7bab107a992be62b`. Frozen D06 criterion
`496b64b7c802cf87e13431a8b22630ea45a352a2`. Actual E14 in
[covariant_translation_stress_dec09.md][E14], eq. (4), immutable blob `c0622959cf28b586e86b71bf18abdea4ca146998`, and
[R158](transported_heat_ward158.md); oriented differential from
[R172](oriented_soft_differential172.md). No route/grade/G change.

**Result.** The full spatially spread literal endpoint-clover velocity
has a small-curvature, source-specific soft spectral bound without
summing the absolute cost of every link. Its leading one-particle
term is the *actual* covariant displacement commutator; a reversed
plaquette relation makes the genuine two-leaf error second order in
the directional differences, apart from a curvature-squared error.
The true fourth-leaf/endpoint average has a separate second-difference
term. This is a fieldwise soft sign-flow supplier in the AP/P law,
not an estimate of a physical signed angular expectation or held heat.

## 1. Operators and exact two-leaf cancellation

All operators act on the original finite site/color/spin space, with
original real seam signs. Fix two different axes `ν,μ`, and write
`K=T_ν, T=T_μ, S=(K-K*)/2, L=K-I`. The shifts are unitary,
with their gauge links in the adjoint representation. Set
`Ω=K T K* T*`, a site multiplier (the closed contractible
fundamental plaquette Q represented in the adjoint). The other
closed face is `Ω_-=K* T K T*=K* Ω* K`. Because paths in each
face have no net winding, the two closed multipliers have no spin
seam. Put `M=I-Ω*, M_-=I-Ω_-*=K* M* K`.
Then
```
 A=[S,T]T* = (M K - M_- K*)/2
 B0=skew((M-M_-)/2),     skew(X)=(X-X*)/2,
 A-B0 = [(M+M*)L - L*(M+M*) + L*(M*-M)L]/4.
```
Indeed A=S-TST* is anti-Hermitian; subtract the constant matrix
multiplier before taking its skew part. The unsubtracted remainder is
`(M L-K* M* K (K*-I))/2=((M+M*)L+L*M*L)/2`.
Also `M+M*=(I-Ω)(I-Ω*)`. Thus the compressed error contains
one curvature times **two** differences and curvature squared times
one, not one curvature times one ν-difference.

Let `B=ad[(Q_+-Q_+^{-1}-Q_-+Q_-^{-1})/4]`, with
`Q_+` and `Q_-` based paths `(+ν,+μ,-ν,-μ)` and
`(-ν,+μ,+ν,-μ)` in the fundamental representation. This is the
positive-μ two-leaf multiplier. Write `C_T X=TXT*` and
`F=ad(F_{νμ})`. Changing the base point of the opposite two oriented
leaves gives exactly
```
 F=(B+C_T^{-1}B)/2.
```
For a fundamental SU(2) quaternion Q with real part q0, its actual
adjoint satisfies
`Ad(Q)-Ad(Q)^* = q0 ad(Q-Q^{-1})`.
This follows from the axis-angle formula on the generator scale
`T_a=-iσ_a/2`; it is not equality without q0. Hence
`||B-B0||≤C κ^3`, where κ is the maximum fundamental chord
`||Q-I||` over the full original lattice; use `1-q0=||Q-I||²/2`
and `||Q-Q^{-1}||≤2||Q-I||`. The corresponding adjoint chord
is at most `2κ`. In particular all bounds stated using κ are
valid on the complete finite field space, though useful only when
the relevant curvature is small.

## 2. Literal endpoint average and variable profile

Let E multiply the real periodic test ε, `ρ=||ε||∞`,
`σ=max_{x,j}|ε(x+j)-ε(x)|`, and use the unchanged E14 fermion
generator `B_F=(ES+SE)/2`. For the positive stored μ-shift,
the true derivative has `(Y T)T*=(EF+C_T(EF))/2=:B_Y`;
for μ=ν the actual Y shift is zero. For μ≠ν,
```
 B_Y - ((E+C_T E)/2)B
   = [ E(C_T^{-1}B-B)+(C_T E)(C_TB-B) ]/4
   = E(C_T+C_T^{-1}-2)B/4 + ((C_T E)-E)(C_TB-B)/4.
```
The notation in the last line means multiplication by E of the
displayed linear second difference applied to B. Put
`χ=max_{μ≠ν}||[T_μ,B]||`, the true one-step parallel-transported
difference of this rooted two-face multiplier. It is bounded by Cκ
without any smoothness assumption. For `T=T_μ`,
`(C_T+C_T^{-1}-2)B=-[T^*,[T,B]]`.
Testing the commutator with T*−I gives
`χ (||(T-I)ξ|| ||η|| + ||ξ|| ||(T-I)η||)` on vectors ξ,η;
also one product derivative of E costs `σ χ`.
There is no approximation to the endpoint row.

For any μ, direct noncommutative expansion gives
```
 [B_F,T]= ( E[S,T]+[S,T]E+[E,T]S+S[E,T] )/2.
```
After multiplying by T* its first two terms correspond to
`(E A+A C_T E)/2`. Both retain the actual test placement. After
writing the remaining two against S on one input, their bounded
bilinear cost on vectors with directional norms ≤g is Cσ g,
not Cσ; this also covers μ=ν, for which A=Y T=0.
For the `(M+M*)L` and two-sided L terms of §1, moving E
to an input generates at most one product difference of E.
Multiplication and shifted multiplication by ε preserve the bounds
`||Eη||≤ρ||η||`,
`||(T_j-I)Eη||≤ρ||(T_j-I)η||+σ||η||`;
they apply also to `C_T E` on the equal torus. Another fixed
shift of an input costs at most its existing directional norm
plus twice the difference in that direction: for unit ψ,
`||(T_j-I)T_μ ψ||≤||(T_j-I)ψ||+2||(T_μ-I)ψ||`.
These statements hold with AP/P seam, including for T*.

## 3. Original Hermitian Wilson compression and soft-flow price

For homogeneous real m write
`D=m+W+Σ γ_μ S_μ`,
`W=Σ(I-(T_μ+T_μ*)/2)≥0` and `H=γ5 D`.
Let `Π_s=1_{|H|≤s}` and `g=min(2,sqrt(2(|m|+s)))`.
For any unit ψ in its range, all four directional differences,
forward or backward, have norm at most g: their squared half-sum
is `Re〈ψ,Dψ〉-m≤s+|m|`, and the unconditional bound is 2.
The same estimates hold after multiplication by the fixed unitary γ5 and by the Wilson
spin projections (fixed contractions), because both commute with
all direction shifts, whether or not they preserve the soft subspace.
In the full original affine fermionic tangent
`J=Y H+[H,B_F]` we therefore obtain
```
 ||Π_s J Π_s||
 ≤ C { ρ[κ g²+κ² g+κ³+χ g] + σ(g+κ) } =: j_s.
```
Indeed apply §§1–2 to the forward term
`YT+[T,B_F]` of each Wilson hopping row, to the backward term
by adjoint (B_F skew), and finally to the fixed spin coefficients.
`B_F` commutes with γ5 and the homogeneous mass. The σ charges
include the product-difference errors `σ κ g, σ κ², σ χ`
and use bounded κ,χ,g. No derivative of the spectral projector is
taken. For generic weak fields use χ≤Cκ and `g≤2`; this improves
the trivial O(ρκ) bound on the *diagonal* soft motion when κ,g→0
and σ is small. A curvature field with smaller parallel differences
has the more precise quadratic directional price. It is not claimed
that typical physical fields have globally small κ or χ.

In the original AP/P signed differentiation identity use
`G=∏(s_i^{2ℓ}+v^{2ℓ})^{1/(2ℓ)}`, `r_v=P/G`,
`M_u=∏max(s_i,u)` and `0<v≤u/4, ℓ≥1, n=6V`, with paired
skew singular values. The commutator `[H,B_F]` has zero trace
against `(P H^{-1}) f_v(H²)`, including at zeros by polynomial
continuity. Thus J here applies to the *actual gauge orientation
differential* `Yr_v`, without changing either source slot.
The pairing is signed before estimating it. The following bound
holds pointwise:
```
 (G/M_u)|Y r_v| ≤ (C_ℓ/u)
       [ j_v + n(2v/u)^(2ℓ) j_u ].
```
For `s_i≤u/2`, each other such pair supplies `≤1/2` in
`|P|/M_u`; the selected pair cancels the inverse at cost `1/u`.
Summing these pairs costs no n since `h 2^(1-h)≤2`. On
`s_i≤v` use `j_v`; above v, dyadically to u/2,
`j_{2^k v}≤2^k j_v` and the weight decays as
`2^{-2ℓ(k-1)}`. On the upper band
`2^{k-1}u<s_i≤2^k u, k≥0`, pay n, the geometrically
small weight `(2v/u)^(2ℓ)2^{-2ℓk}`, and
`j_{2^ku}≤2^k j_u`. Exact zeros are included by the
Pfaffian adjugate; do not interpret this as a bound on a bare inverse.

For any original gauge-integrable two-source weight `W_{12}`, use
the actual signed denominator and integrate the inequality:
```
 Z^(-1) ∫ e^(-S_g) |W_12| G |Yr_v|
 ≤ (C_ℓ B_u/u) E_{sharp,u}[|W_12| (j_v+n(2v/u)^(2ℓ) j_u)].
```
Here `B_u=Z^sharp_u/Z` and the positive sharp law uses
the complete original `M_u`, not a held/exterior conditional
law. This does not bound the last expectation or B_u.
At the growing geometry of R172, `u≈a≈N^-1/2`,
`v≈log²N/N_min, ℓ=5`, the upper-band coefficient tends to
zero, while the remaining j and the source weight still require
an annealed estimate. In particular this does not yet recover a
power of a for generic logarithmically small physical curvature.
The two genuine source contacts and physical marked heat
comparison are unchanged. Strict all-AP R160 H4 remains a distinct
positive-law problem; neither an ensemble sign nor D06/D10
closure is claimed here.

[E14]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/55730963e6a2ea757c40539c7bab107a992be62b/n1/research/overlap_adjoint_20261205/covariant_translation_stress_dec09.md
