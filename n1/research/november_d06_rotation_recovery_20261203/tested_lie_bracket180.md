# R180: the genuine finite-row E14 bracket is not identically annihilated by the original rational Wilson cofactor

D06 Issue #300, evidence PR #303. Parent
`9cfd37664c204c7290a9b4a4d459a78aa5ca2f60`, live main input
`27a1f7ceeaf530c5507ea4d5674a9faf37d64b9c`. Original AP/P Wilson–Majorana
operator throughout. This is a pointwise finite-cutoff noncancellation for
the allowed E14 family of real periodic profiles with a specified member.
It does not concern the sign or size of the signed average.

## 1. A genuine bracket-induced link direction

Use R179 W_br and the R178 exact covariant resolvent R_ρ. In the
fourth-leaf slot for ν, the link velocity tester is proportional to
ε(x) [−2Q_μ(I+T_ν*)R_ρ W_br]_(νμ)(x), μ≠ν. Its insertion in δH is
the actual Wilson forward/backward variation for that link velocity,
not a one-sided artificial hopping. The factor 1/4 in the endpoint
average does not affect nonvanishing. R178 explicitly permits a real
periodic profile ε; take ε=1_{x=x*}. This is a delta profile, not a
proof for a prescribed long-wave sine test.

Take periods at least six. Put U_i(0)=q_{a_i}(2t), i=0,1,2, in each
x₃ slice, all other links trivial, and U₃=I. Here q is the R179
rational chart and a₀,a₁,a₂ are the quaternion axes i,j,k. Then
the linear B coefficients are ordinary curls of f_i(0)=a_i,
f=0 elsewhere. Let ν=1 and x*=e₀ (in a fixed x₃ slice). At order t²,
first replace R_ρ in the velocity by the identity; R_ρ in this coefficient
is the free resolvent. Use Q_μ=2−shift_μ−shift_μ⁻¹ and T* a backward
shift for the leading stencil. The integer coefficients are
```
μ   (−2Q_μ(I+T_ν*) W_br)_[t²]    F_μ^g_[t]        dot
0           (  8,   0, 16)          (0,0,0)        0
2           (−16, −32, −8)          (1,0,−1)      −8
3           (  0,   0,  0)          (0,0,0)        0
```
Use the R179 explicit cube and mixed-hop stencils to compute these
entries; the accompanying strict Python checker performs this linear
curl / exact quadratic bracket / adjoint exterior stencil calculation.
The color inner product is a strictly positive multiple of the printed
Euclidean dot product. With the true R_ρ the t³ pairing coefficient is a
rational function of ρ>0 (at this order only the free resolvent matters).
Multiplication by ρ and taking ρ→∞ gives the nonzero table sum, so
it is nonzero for all positive ρ except a finite exceptional set,
including generic permitted 0<ρ≤1. This argument does not use a
large ρ in the final pairing.

## 2. Wilson closed words witness noncancellation

At constant real input mass m, H²=D†D. For n≥2 the coefficient of
m^(2n−4) in Tr H^(2n) is a gauge-independent term plus
```
4 c_n Σ_p Tr_Ad Q_p,
c_n = n(n−1)(2n²−4n−3)/6 ≠ 0.
```
Terms of higher m-degree use at most three hops and have gauge-independent
trace. To see the displayed coefficient, expand the alternating D†,D
factors and select four hopping slots 1≤i<j<k<l≤2n. A nonplaquette
four-hop closed word backtracks and has trivial color transport. For each
plaquette orientation and root, the Wilson spin trace is
4(1−a−b−ab), a=(-1)^(i−k), b=(-1)^(j−l), by anticommutation of
the two distinct Euclidean gamma matrices. It equals −8 exactly
when a=b=+1 and +8 otherwise. The negative count is
2C(n,4)+C(n+2,4)+C(n+1,4): all four slots of the same parity
or the two alternating-parity patterns. The signed count is c_n
as displayed. Multiplying by (-1/2)^4 and by the eight orientations
and roots gives 4 c_n per plaquette. None of these four-hop
words winds or acquires an AP sign, even at the seam. Longer
words in the full matrix or higher terms in the mass polynomial
do retain the original AP/P signs.

For the bracket velocity J=δH, Tr(H^(2n−1)J)=δTr H^(2n)/(2n).
Near the flat field, the adjoint plaquette gradient is −8 times
the fundamental E_g gradient at linear order, by
Tr_Ad Q=(Tr Q)^2−1 and E_g=Σ_p(1−Tr Q_p/2). Thus the coefficient
of m^(2n−4) of this tested moment has nonzero t³ coefficient by §1.
It follows that for a sufficiently small fixed nonzero t, generic ρ
and generic constant positive m this moment is not zero. Choosing
m>0 also ensures H invertible: Re D≥m I. We keep the actual oriented
Pfaffian P, which is nonzero at these fields, rather than replacing
it by a modulus.

## 3. Rational band, source weights, and scope

For any original R172 order ℓ≥2 use the difference of true rational
filters f_v−f_{2v}, f_v(z)=1/(1+(z/v)^(2ℓ)), in the signed cofactor
(PH^(-1))(f_v(H)−f_{2v}(H)). Its leading v^(-2ℓ) tested
coefficient is a nonzero constant times P Tr(H^(2ℓ−1)J), which is
nonzero by §2. For ℓ=1 the first v^(-2) coefficient is zero since
Tr H² is gauge independent, and the v^(-4) coefficient instead
uses n=2 and is nonzero. Thus the full tested band at the given
field is a nonzero rational function of v, not merely a truncated
word sum; it cannot vanish on any open admissible positive-v
interval. The large-v expansion detects nonidentity only and
does not estimate the small-v coefficient. This claim uses the
original filter family, not an arbitrary corrected score.

Fixed nonzero centered polynomial gauge source slots multiply this
test by their true product; this cannot make it identically zero on
field space because each factor is real analytic on the connected link
space and individually nonzero as a function. This argument does not
control its size on the fixture or apply when a centered slot is
identically zero. The obstruction concerns the bracket piece alone,
not cancellations with the cubic residual, resolvent mass remainder,
cofactor derivatives or other physical Ward terms. No assertion for
the fixed physical sine test, all-AP marked heat, tuned critical mass,
or signed normalized H4 target.
