# Independent ordinary first-positive J_i C and S p_i B center moments

This checks the lower-order consistency of the accepted actual two-scale center product constraint, not its unknown absolute second-positive physical value. In the raw ordinary f=ε convention and unit τ=g/(32π²), compute the specified holomorphic center integrals from θ=1 to1/2 with u_i/a_p (the dual relative p_i coordinate), as in that actual source note. Ordinary κ/σ/t matching is not assumed. Use previous exact PA,PB,PC,K=−PA/2+PB+PC; δK=0.

## Mixed spin-gauge line

For each term use the independently signed ordinary mixed source covariance of the prior SC note. If hard spin at x and hard b at y the normalized t kernel sign is − for emitted n, + for emitted m, color ε(emitted,bcolor,hardcolor); if b has derivative bdir, add the indicated y difference. If hard spin at y and b at x, exchange the derivative endpoints. Retain the odd slots in original field order, substitute the emitted odd field at the hard slot, then reorder only once into the displayed surviving spin, emitted spin order.

For L_B use p_i B=2 b b_i, and both possibilities of which b is contracted; S's hard spin is at x and survivor at x; gauge spectator at y. If hard was first in S, emitted crosses one remaining odd spin (minus); if hard second it crosses none. Thus sign (−1)^(1−hard-index), in contrast to the earlier SC with an extra C odd spectator. For L_J, J_i=c_i.b at x, C=c1.b2−c2.b1 at y. Hard in J gives emitted first then C spectator, reorder once to C spectator then emitted (minus); hard in C gives J spectator then emitted (plus). Include C term sign. All spectator Taylor terms at the two moving roots (including surviving b derivatives), emitted Taylor and explicit u_i factor, evaluated by same exact angular and Leibniz formulas. Total spectator+emitted extra degree is 2−(surviving b derivative degree), whereas mixed line derivative count is one larger; smooth convolution polynomial ambiguities through its emitted degree are killed by the derivatives (unlike earlier SC cubic marginal ambiguity). Integrate each symbolic θ polynomial exactly with rational bounds 1→1/2. Exact output in raw τ units:
 
  (L_J)_mixed = (17 PA−13 PB+8 PC)/144,
  L_B = (−2 PA+4 PB+4 PC)/36 = K/9.
 
No b-b cross-root in L_B since both hard b's at B same root; same-color b pair prevents a color-antisymmetric own-root leading b emission in this tree. No ordinary same-chiral separated b-b contraction in the zero-order source.

## Additional b-b emitting b tree (must not omit)

L_J has one hard b from each root and two unchanged spin spectators. Use canonical Euclidean D=∂+g[A,·], F canonical, positive bosonic Yang–Mills action plus background covariant Feynman gauge. For fluctuation A the quadratic gauge operator is K_{μν}=−D²δ_{μν}−2g ad(F_{μν}). Derivation: the cross of the two covariant derivative terms with gauge fixing yields −g/2 times a_μ[F_{μν},a_ν], and the background F times [a,a] gives the same −g/2; putting 1/2 in front of the operator yields −2g. The variation of the inverse free covariance is NEGATIVE inverse–variation–inverse, hence the curvature spin vertex contributes +2g f_{c b a} F^c_{μν} between gauge colors a at x, b at y. The scalar connection-derivative term in −D²δ contracts the hard line vectors L_x,L_y in span(n,m); their dot product is identically zero (both n,m null and mutually null). Covariantized F-end linear variation at this order is similarly contracted with a hard vector in this null span, and vanishes; longitudinal gauge-fixing contributions with a hard divergence vanish by the transverse linear curl (in a common actual gauge would still need the physical Ward contact check).

L_x=m ∂_{x,n}G_x−n ∂_{x,m}G_x, L_y similarly. Then
 
 F_{μν}L_x^μ L_y^ν = F_nm(∂_{x,n}∂_{y,m}−∂_{x,m}∂_{y,n}) G_x G_y.
 
The original canonical relation a=2A, Fraw_nm=2Fcan_nm=8b gives Fcan_nm=4b. Two b input conversions 1/16 and one emitted Fcan conversion 4 multiply 2g to g/2. Common log −1/(16π²) gives −τ, color f_{cba}=−ε_{abc} gives **+τ ε_{abc}**. This sign is derived before any δ-rank test. Additional b derivative at y is attached to the full scalar convolution and derivatives act before evaluating x=θu,y=(θ−1)u. Spin spectators remain in their original order J-spin then C-spin; no odd contraction. Exact angular and θ integral gives
 
  (L_J)_{bb}=−7 PA/48+7 PB/48.
 
Combining the separately derived terms:
 
  L_J^(ordinary,1) = K/18,
  L_B^(ordinary,1) = K/9,
  L_J^(1)+(1/2)L_B^(1)= K/9, δ(...)=0.
 
This exact δ-closure is an independent consistency check of the arrangement of both endpoint signs, derivative distributions, b-b gauge vertex and the ratio b/t=2 in the earlier actual geometric Ward. In particular omitting the b-b graph gives a nonclosed combination. It supplies the missing first-order **ordinary** kernel target of the low center-product experiment; the nonkernel actual constraint is a second-scale one, not this first coefficient.

If in a matched raw formal gauge D=δ+τ Q1bar+..., with Q1bar K=−δR/6 from the pinned exact exterior benchmark, a combination whose first term is τ K/9 has its second-order nonkernel projection shifted by −τ² R/54 from the moving exact kernel direction. This is only a conditional gauge-accounting observation; the actual K shell moving source/gauge has the separate accepted correction +bR/8 and cannot be interchanged. A direct second-positive ordinary L_J,L_B calculation would have further connected gauge-spin and gauge-merging channels; the present first kernel check does NOT determine it or substitute the actual t,b,σ values. In particular do not replace actual t/b by 1/2 in a second-scale measurement.

Exact checker 6875B SHA256 3a908f2d6a8d076a79e8627aea589815df7a932f07d416cec8699ba8cac02889, output1872B 50bd93647de460f8b105fc2ff7e837dba3b1d6d8a4221418a445ed6b3dc3de19. It independently computes all angular allocations in each line before comparing to K; source dependency pinned N10 exterior benchmark. No actual physical endpoint source/first coefficient, ζ/g, raw Q2 or score.
