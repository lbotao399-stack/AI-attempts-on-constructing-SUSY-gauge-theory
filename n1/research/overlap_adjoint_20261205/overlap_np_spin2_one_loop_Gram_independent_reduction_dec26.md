# Independent spin-two diagonal Gram reduction: quartic, cubic-source, propagator and ladder
26 December 2026 UTC, independent reviewer. Named ordinary MS (four-dimensional external polarization and d-dimensional internal index continuation), no actual lattice weak-order supplier or score. Cross-check against 947local np-MOM-one-loop-diagonal-reduction-dec27.md.

## Polarization and topology
Canonical Euclidean F_nm^a=L^a+g B^a, n=U=e1+i e2, m=V=e3+i e4, reflected/conjugate W=e1−i e2 and same V. This is OS polarization because conjugation then time reflection leaves V unchanged and maps U→W; U·W=2, all other null dot-products zero. U∧V and W∧V have opposite duality. L=∂_U A_V−∂_V A_U, B=f^{abc}A_U^b A_V^c, O0=L²,O1=2LB,O2=B². Tree D=G(r), G=C(x²)^−α, α=d/2−1, C=Γα/(4π^{d/2}), prime=∂_V^r. LL′=−2D'', T=8 d_A(D'')². All O1O1 cross contractions zero because A_V contracts neither opposite source gauge letters nor opposite L′. O2O0 forces scaleless same-source tadpole. Remaining −S4 O0O0, −S3(O1O0+O0O1), +1/2 S3² O0O0 (rung or self-energy; two direct O edges disconnected; zero direct edges with both same-source lines to one vertex vanish by f^{aac}=0). Ghost/gluino pairs contribute only dressed line self-energy. Coupling and primitive composite convention as 947local.

## Quartic checked independently
S4=(1/4) f^{abc}f^{ade}A^b_μ A^c_ν A^d_μ A^e_ν. Only x assigned b,e or c,d survives; each color −C_A d_A, eight Wick copies, minus expansion gives +2 C_A d_A∫(l_x·l_y)²=+8 C_A d_A∫(∂_V G_x)^2(∂_V G_y)^2. Independent Feynman parameter integral uses V²=0: shift z=t x+w, angular integral of (V·w)^k vanishes for positive k. Thus
∫ (V·(x−z))²(V·z)²/[(x−z)²]^d[z²]^d dz = π^{d/2} Γ(3d/2)/Γ(d)^2 (V·x)^4 (x²)^−3d/2 B(2−d/2,2−d/2).
W4/T = g² μbar^{2ε} C_A [α²/(α+1)²] C² π^{d/2} Γ(3d/2)/Γ(d)^2 B(ε,ε) t^{2ε}. Expand B=2/ε+O(ε) and rational derivative −1−3H5+4H3=−31/60. With a=g²/(16π²), ℓ=ln(μt e^γ/2):
W4/T = C_A a(5/3)[1/ε+2ℓ−31/60].
This matches 947local independently.

## Mixed cubic-source calculation, both endpoints (pending another-lane Wick sign replay)
Set G_x=G(x−z), G_y=G(y−z), A=G_x, B=G_y, primes on A,B their respective source derivatives. S3=f^{abc}(∂_μ A_ν^a) A_μ^b A_ν^c. For color-labeled profiles (P,Q,R) at vertex with colors a,b,c, antisymmetrized contraction is
[(Q·∂)P]·R−[(R·∂)P]·Q + [(R·∂)Q]·P−[(P·∂)Q]·R + [(P·∂)R]·Q−[(Q·∂)R]·P,
where ∂ is vertex derivative. Only two possible direct source edge types:
(i) direct L^a→L′, remaining z profiles P=l_y, Q=U A, R=V A. Dot Q·R=P·R=0, P·Q=−2 A B′; substitution gives −2 A² B''+2 A A′ B′. For I=∫A²B, this integrates to −3 I'' (prime on r=x−y). Direct edge −2D''.
(ii) direct A_U^b→L′, remaining P=l_x, Q=l_y, R=V A. The only nonzero dot l_x·l_y=2 A′B′. Cubic contraction is 2 A(−A′ B''+A''B′), direct +2D′. Using (A′)²=α/[2(2α+1)] (A²)'', this integrates to −c I''' with c=(3α+2)/(2α+1).
Multiply source factor 2, two choices of direct opposite letter, minus S3, f²=C_A d_A, double reflected copy. Thus Wmix=C_A d_A[−48D'' I''+16 c D′ I'''].
Riesz I=C³ R (r²)^−γ, γ=d−3, R=π^{d/2} Γ(d/2−2α)Γ(d/2−α)Γ(γ)/[Γ(2α)Γ(α)Γ(d−3α)]. Derivative rules:
Wmix/T=g² μbar^{2ε} C_A C² R [γ(γ+1)/(α(α+1))][−6+2c(γ+2)/(α+1)] t^{2ε}.
C²R=Γ(1−ε)/(16π^{2−ε} ε(1−2ε)); rational prefactor=−1+ε+O(ε²). Candidate Wmix/T=−C_A a [1/ε+2ℓ+1]+O(aε). This result awaits independent second-lane sign replay; no numerical c_O claim.

## Propagator
Primary Grozin hep-ph/0508242 Eq(4.27) Feynman gauge transverse bare gluon correction with T_f=C_A/2 for one adjoint Majorana is a C_A (μ²/p²)^ε[1/ε+7/3+O(ε)]. Longitudinal part drops by antisymmetric L. Fourier p^−2(1+ε) vs p^−2 ratio Γ(1−2ε)/(Γ(1−ε)Γ(1+ε)) 4^−ε (r²)^ε; two null derivatives yield extra (1−2ε)(2−2ε)/[(1−ε)(2−ε)]=1−3ε/2. Two dressed-line choices yield Wself/T=2 C_A a [1/ε+2ℓ+5/6]. This includes ghost and Majorana wavefunction loops, no independent primitive field counterterm if working with bare field Gaussian expansion and composite MS conversion.
As a diagnostic only, pole sum so far (if mixed accepted) 8/3 C_Aa/ε. With +6 C_Aa/ε for two composite renormalization endpoints implied by γ_O=6C_Aa, crossed ladder must have pole −26/3 C_Aa/ε. This constrains but does not evaluate the ladder.

## Exact remaining crossed ladder
Let D(z)=V∂^x_U G(x−z)−U∂^x_V G(x−z), E(z)=V∂^y_W G(y−z)−W∂^y_V G(y−z). They are divergence-free. At each cubic vertex place one x and one y leg, color oriented f^{abc}. Integrate derivative on internal leg by parts in the displayed six terms. Effective internal current
H_ρ(z)=2[(E·∂_z)D_ρ−(D·∂_z)E_ρ]+D_ν∂_ρ E_ν−E_ν∂_ρ D_ν.
Both vertex colors same orientation; four endpoint assignments ×1/2 expansion ⇒ Wlad=2g² μbar^{2ε} C_A d_A∫dz dw H(z)·H(w) G(z−w).
No other connected cubic topologies survive. This is a precise five-propagator two-loop massless coordinate integral with differential numerator, all signs and symmetry factors manifest. It equals a fixed differential operator on the scalar master with separately labeled x1,y1,x2,y2 before taking the diagonal. This residual admits reduction by standard massless two-loop momentum IBP or Schwinger Gaussian integration; neither completed here. Must independently reproduce pole, then finite part, before quoting c_O. This sharp residual is much smaller than general NLO physical Ward problem. At the chosen point ℓ=0, the confirmed finite pieces except ladder are (+5/3)(−31/60)+2(5/6)=29/36; including candidate mixed −1 gives −7/36. Full c_O/C_A is therefore ladder finite coefficient minus 7/36, conditional on mixed sign verification. Named DRED factorization adds −2/3 to this Gram coefficient; lattice MOM matching still needs actual uniform o(a) estimates.
