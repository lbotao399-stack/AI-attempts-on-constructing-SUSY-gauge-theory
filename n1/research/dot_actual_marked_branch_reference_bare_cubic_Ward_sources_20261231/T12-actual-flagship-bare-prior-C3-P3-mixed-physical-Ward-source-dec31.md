# Actual ordinary-only P3 and mixed physical Ward at the stationary field
Source pins: original November 6ca21 §8.4.1, §8.7.2 (8.35), §9.2 (9.5)–(9.9), §9.5.2 (9.22). The ordinary-only incoming bank is the actual bare H₀=I history, not the hard-two branch. The calculation uses the actual uncut finite joint action before selected windows. The true previous r3/c3 and r4/c4 banks are the actual generated fully signed, invariant-color, lifted based-curvature rosters, not arbitrary fitted arrays. At empty history these previous banks are empty. No changed rough law or profile.

## 1. Literal physical action and coefficient
Use the same true odd-width centered physical patch data as actualOrdinaryPredictorDataFromPatches, with the original full ordered offset sample set of mass one. Let v=(A,χ) be joint fine and centered coarse-frame log coordinates, B fixed external coarse field log coordinate. For a real scale τ, fine V=exp(τA), centered compensation Φhat=exp(τχ), external U=exp(τB).

The unmasked incoming base is the full signed spatial average, cardinal 384, of the same positive c_d chord row and actual transported ℓ sine-curvature row. The bare-history coefficient is exactly actualFlagshipBareEllCoeff432. In signed channel h let A_h be actual stored predecessor signed pullback; no extra sign on color. The based sine curvature has coefficients F₁=d₁ A_h, F₂ the ordered four-step BCH coefficient (sine equals log through degree two). A transported kernel row rooted at x has
    E₁=ℓ₀ F₁,   E₂=ℓ₀ F₂+ℓ₁(A_h,F₁).
Here ℓ₁ is the sum of the actual canonical lifted route bracket [Σ_{e∈γ} A_{h,e}, F₁], with stored negative predecessor. It is not another coefficient fit. These are precisely actualFlagshipBareEll0432, actualFlagshipBareEll1432, actualOrdinaryStationaryF1, actualOrdinaryStationaryF2. True spare exponential width in the incoming ℓ coefficients pays the route factor 1+|γ|, hence the first two Taylor coefficients and their finite polynomial directional derivatives sum absolutely at this fixed stage. Chord versus sine square first differs at degree four; the cubic coefficient of the fine base is exactly
    P3_fine=(1/384) Σ_{h,p,c} (c_d F₁ F₂ + E₁ E₂).
No double signed average of the coarse noise: the same actual normalized rooted connector Q and weighted log centering c_y(V) give Qhat_b=c_y Q_b c_z⁻¹, physical Z_b=Φhat_y Qhat_b Φhat_z⁻¹. For U Z_b⁻¹ let n₁,n₂ be its sine coefficients of degrees 1,2; exactly actualOrdinaryJointNoiseJet432 ... 0 and ... 1 from the true unique analytic rooted minimizing frame and its cubic germ. Its cubic coefficient is κ Σ_b n₁ n₂. The P2 positive row convention uses Z₁−B=−n₁, so if representing cubic as one dot product in those same positive rows the second noise component is −√κ n₂, not +√κ n₂.

The previous nonlinear C3 is the literal sum over stored γ and c₁,c₂,c₃ of r_γ T_γ(c₁,c₂,c₃) Π_j ℱ_{γ,j}(V)_{c_j}, with three true ordered curvature occurrences transported to their actual common root. Its degree-three coefficient is actualOrdinaryClassicalC3LeadingComplete432: all three slots must have degree one, so transport corrections begin at degree four. Previous C4 has four vanishing-at-flat factors and contributes nothing through degree three. Both banks are already spatially and color averaged; no new 384 factor. Original absolute cover coefficient reserve with a true route-length moment ensures termwise derivatives on a fixed analytic neighborhood; a non-absolutely convergent prior is not a physical bank here.
Thus the full cubic is precisely
    P3(v;B)=P3_fine(A)+κ Σ_b n₁ n₂+C3^[3](A),
as defined in ActualFlagshipBareJointP3Physical432.lean. The compound actualOrdinaryJointP3_432 is a donor only; its inherited ell history and its stationary A0 are different. The actual ordinary-only force is the unit-column first derivative of this P3 at v_B=(A₀B,0), not at its tree-gauge representative.

## 2. Literal physical fine gauge law and exact mixed correction
Use real analytic fine gauge g_x(s)=exp(su_x), external U unchanged, and the SAME actual predictor branch on the small flat germ. The stored fine oriented link becomes g_x V_e g_z⁻¹. In logarithmic coordinates
    x_e(τ,s)=τ A_e+s(u_x−u_z)+τs b_e+O(s²,τ²s),
    b_e=½[u_x+u_z,A_e].
This formula follows by two BCH products, and already has the correct stored predecessor sign after the channel read.

The actual pair objective depends on framed pair transports, invariant under simultaneous gauge covariance and a left root constant; its rooted near-flat minimum is unique by the actual finite protected Hessian. Therefore its ROOTED frame transforms by g_root h_x g_x⁻¹; no new minimizer/tag. The normalized complete bond sample mean transforms at its endpoint roots because real quaternion normalization commutes with left/right SU(2) multiplication. Centering changes the root constant, and the centered law is
    hhat'_x=c_y(τ,s) hhat_x(τ) g_x(s)⁻¹,
    Qhat'_b=c_y Qhat_b c_z⁻¹.
The left constant exists uniquely near identity by the actual weighted-log center condition and identity derivative in the constant (sample mass one). Denote H_x=[τ]log hhat_x, with actual complete sample mean zero. Write log c_y=s C₀,y+τs C₁,y+... (no pure τ term). BCH and actual weighted mean give
    C₀=Σ_d w_d u_{x(d)}=Qbox u,
    C₁=½ Σ_d w_d [H_{x(d)},u_{x(d)}],   w_d=L^(-4J).
Indeed the mixed bracket [C₀,H_x]/2 vanishes after averaging; no omitted root term. Compensate exactly Φhat'_y=Φhat_y c_y⁻¹. Then physical Z'_b=Z_b identically, and its frame coordinate logarithm has first gauge term −Qbox u and mixed term
    b_χ,y=−C₁,y−½[χ_y,C₀,y].
Thus the linear gauge tangent is exactly actualOrdinaryJointRtot432 and b=(b_e,b_χ) a physical joint tangent on the SAME actual field. This corrects the nonlinear gauge variation; omitting b away from the stationary field would generally be false.

## 3. Exact Ward, including a direct row-level verification
Both physical fine base terms are gauge invariant: each rooted curvature/transport row transforms by one adjoint at its root, hence its chord or Euclidean color norm is unchanged. The retained C3/C4 invariant color tensor contracts only common-root adjoints. The one physical soft penalty is unchanged because Z_b is unchanged. This holds for the same full signed channel average with no extra variable or mask in this uncut stationary calculation.

For clarity the Ward coefficient can also be checked before scalar summation. Let r=Rtot u. For an actual signed source row rooted at x, gauge covariance implies
    D F₂(A_h)[r_h]+F₁(b_h)=[u^h_x,F₁(A_h)],
    D E₂(A_h)[r_h]+E₁(b_h)=[u^h_x,E₁(A_h)].
These are the mixed τs coefficients of the actual nonlinear curvature and transported row transformation. The degree-one variation F₁(r_h)=E₁(r_h)=0 is exact actual plaquette telescoping. Pairing the two identities with F₁,E₁, respectively, kills the bracket by antisymmetry of the real iPauli adjoint. The one physical noise row satisfies D n₂(v)[r]+n₁(b;0)=0 because its entire group residual is invariant, and n₁(r;0)=0. Both are mixed/first coefficients of U Z⁻¹, not chosen row fit identities. The prior cubic derivative in the gauge slot vanishes term by term: each numbered linear based plaquette struck by Rfine u is the closed-path telescope. This is the new native source candidate ActualFlagshipBarePriorC3Gauge432.lean, using the actual paper stored-link path definitions. In particular no independent prior-array Ward assumption exists at degree three.

Summing the row identities gives
    D_v P3(v;B)[r]+D_v P2(v;B)[b]=0.
Equivalently compare τ²s in the exact gauge-invariant physical action: degree 2 contributes DP2[b], degree 3 contributes DP3[r], all higher degrees contribute zero; no extra factorial. The previously reviewed native source actualFlagshipBareUncutP2Directional432 supplies vanishing of DP2(v_B;B) on EVERY actual real physical joint tangent, so this particular b is permitted. Consequently
    D_v P3(v_B;B)[Rtot u]=0,    Rtotᵀ f_B=0.
The final matrix identity follows because P3 is a homogeneous finite-dimensional polynomial: the frame coefficient of degree two is quadratic in A by differentiating the true analytic unique minimizing equation, center is the actual mean/BCH coefficient, and the normalized connector coefficient of degree two is quadratic. Since complete ell/prior derivative series converge absolutely, the true unit-column derivatives give its full real linear differential. The transpose is the actual physical counting transpose. No gauge-invariant property of P3 at arbitrary v is assumed; the mixed quadratic term is indispensable.

## 4. Exact remaining source boundary
This closes the mathematical cubic force Ward for the ordinary-only actual retained bank once the inherited bank is the true prior generated absolutely summable roster (the base bank empty). It does not prove that roster’s all-history uniform C3/C4 norms, the selected nonlinear action C′, or all guarded assignment roots. The two native draft files are just the actual ordinary-only polynomial rebind and prior closed-plaquette leaf. Native registration still needs the actual group-level second jet interchanges (particularly the centered predictor actualOrdinaryJointNoiseJet432 coefficient equals the nonlinear covariant physical branch through second order) and full finite differential receiver; not a new assumption that the actual numerical f_B is horizontal. Prior C3 coefficient source is the actual accepted Laurent/exterior lifted previous-stage correction, with the literal true physical earlier-stage invariant transport bank and summability; no arbitrary type of prior scalar weights should be passed off as that source. The completed Q kernel and gauge completion are separate Author sources. No native replay or score claimed.
