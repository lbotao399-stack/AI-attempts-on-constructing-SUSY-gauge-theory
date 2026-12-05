# Exact first top moment controls seen GW pressure; local detectability and chirality transport

This is a sufficient criterion, not an ambient bound. It separates the actual C14 normalized top at the **same physical mass** from the unsigned rooted low spectral mass a particular canonical block misses. All definitions use the original native overlap and transport, real AP, exact Gaussian top normalization, original Wilson/collar Haar law, and no artificial fermion inverse.

## 1. First normalized canonical top moment, with native Kramers gain

At m>0 denote G=D_m^-1, p_m=Pf(CD_m)>0, Z_m=∫g p_m. Use the original canonical coisometric Q_b with actual parallel transports, P_b=Q_b†Q_b, terminal rank r_b, c_b=(1−b^-1)/2 and τ=(b c_b)^−1. The same exact Gaussian contact construction at this mass is
    T_{b,m}=c_b^(r_b/2) Pf(C[D_m+τP_b]).
It is the true top density at m, not a massless top reused without proof. The native positive massive law with density g p_m/Z_m will be used in all pressure estimates. Define deterministic baseline and random ratio
    C_b^base=c_b^(r_b/2)(1+τ/(1+m))^(r_b/2),
    W_b=T_{b,m}/(p_m C_b^base).
This division removes only a known scalar, not a gauge determinant.

The exact determinant lemma gives T/(c_b^(r_b/2) p_m)=|det(I+τQ_b G Q_b†)|^(1/2). For positive Hermitian A and Hermitian B, |det(A+iB)|≥det A by conjugating with A^-1/2 and taking the product |1+iλ|. From native GW,
    (1+m) Re G=I+m G†G,
so the Hermitian part of terminal I+τ Q_b G Q_b† equals (1+τ/(1+m)) I + τ m/(1+m) Q_b G†G Q_b†, using genuine coisometry. Hence
    W_b ≥ sqrt det(I+α K_b),    α=τ m/(1+m+τ),    K_b=Q_b G†G Q_b† ≥0.

In the actual real adjoint model, the original spin-charge antiunitary J commutes with D_m (hence G†G) and has J²=−I. The literal real adjoint spin-diagonal block row Q_b intertwines this same local J on the full and retained spaces. Thus K_b has the native Kramers multiplicity, including any zeros. For its distinct paired eigen-slots,
    sqrt det(I+αK_b)=∏_pairs(1+αλ_i) ≥ 1+(α/2)Tr K_b.
This gains a **first** genuine top moment, not a presumed squared moment or low-rank truncation:
    m E_m Tr(P_b G†G) ≤ [2(1+m+τ)/τ] (E_m W_b−1),
    E_m W_b = Z_{T_{b,m}}/(C_b^base Z_m).
If using an alternative Q that does not preserve the antiunitary, the sqrt determinant still controls the second normalized moment, not this first-moment inequality.

The exact physical mass pressure relation (see OVERLAP_EXTERIOR_PF_SCORE_GW_ROOTED_INFLUENCE.md) is
    m E_m Tr G†G = m d+2(1−m²)∂_m log Z_m,   d=12V.
Consequently E_m W_b−1≤C τ V would supply the seen part of a uniformly bounded pressure derivative density. The genuine unlifted terms missed by the chosen block are separate. The same pointwise comparator can be integrated against an absolute raw-source law for a diagnostic, but its actual top ratio then has that additional raw weight and is not Z_T/Z_m or any signed normalization.

## 2. Actual local curvature-form detector: no uniform fine max assumption

Let A denote the covariant kinetic Laplacian. For each original b-cell B, the exact block variance identity in its root transport frame is
    ||(I−P_b)v||²_B = (1/(2|B|)) Σ_{x,y∈B} ||U_Tx v_x−U_Ty v_y||²,
where U_T are the true monotone transport paths of the canonical block. Compare their relative transport to a fixed short ordered coordinate path y→x using true elementary plaquette swaps. Define
    c_B(y)=|B|^-1 Σ_{x∈B}( Σ_{p∈S(x,y)} ||I−Ad U_p|| )² ,
with S(x,y) a deterministic multiset of elementary squares used in that comparison. One may arrange |S|≤C b² and uniformly bounded square multiplicity: first sort each monotone root path into axis order; each pair of directional steps swaps at most once, and the coordinate levels of that pair determine its plaquette, so a given plaquette cannot recur in that sort. Next commute the at most eight signed axis segments of the concatenated relative root path into the ordered short path before deleting opposite neighboring overlaps. Each segment swap is one rectangular array of distinct plaquettes; there are only a fixed number of such swaps. Everything stays in B in contractible cell coordinates; true AP signs cancel around elementary plaquettes. Consequently c_B(y)≤C b² E_W(B), but keep its literal spatially weighted definition when sharper.

Use squared triangle estimate for the variance. The short-path difference telescope has length O(b); summing over x,y, each nearest-neighbor edge is used by O(b^5) ordered pairs in four dimensions (three transverse endpoint coordinates remain free and two along that edge axis), and division by |B|=b⁴ gives kinetic coefficient O(b²). The relative transport error contributes exactly the local weighted c_B(y)||v_y||² bound. Thus for every true field
    I−P_b ≤ C b² A + M_{c_B}.
Use the actual overlap form inequality of OVERLAP_NATIVE_CURVATURE_CLR_AND_MASS_PRESSURE.md (not just its eigenvalue count), namely A≤C(D†D+V_F), with V_F the native rooted decaying curvature convolution. Therefore
    I−P_b ≤ C b² D†D + M_{v_b},    v_b=C b² V_F+C c_B.
This is valid with actual sharp O(1) local curvature where it occurs; no global flat chart is assumed.

For 0<m≤1/2 choose s=√m. The high part of mG†G (|D|>s) has bounded operator norm C, so its entire missed trace ≤CV. For the low part, the kinetic term contributes ≤C b² m V because λ²/(m²+(1−m²)λ²)≤C. Split the actual nonnegative weighted low density R_s(x)=tr[P_{|D|≤s} G†G](x,x) at v_b=1/2; the good term is at most half the total m Tr G†G. Thus exact sufficient estimate:
    m E_m Tr G†G
      ≤ C [ V(1+b²m) + (E_m W_b−1)/τ
                 + E_m Σ_{x:v_b(x)>1/2} v_b(x) m R_s(x) ].
Hence bounded b²m, genuine normalized first top budget E_m W_b−1=O(τV), and an O(V) **actual rooted bad-band trace** prove the desired pressure derivative/V=O(1). A small bad-cell fraction or cancellation of signed density does not imply the third condition. If the original top detector happens to see all low spectral vectors with uniform angle, it alone makes the missed low term comparable to the seen one and this geometric failure estimate is unnecessary.

## 3. Precise missing low detectability and chirality interpretation

For any original Q_b put M_b(t)=Tr[(I−P_b) 1_[0,t](|D|)]≥0, a true weighted missed multiplicity. An alternative sufficient criterion to the preceding geometric one is a genuine annealed bound E_m M_b(t)≤C V t for m≤t≤√m (including at t=m). Stieltjes partial summation then bounds the missed pressure by
    C E_m M_b(m)/m + C∫_m^√m m t^-3 E_m M_b(t) dt + CV ≤ CV.
Conversely uniform pressure implies E_m M_b(m)≤C V m, since each weighted physical slot ≤m contributes ≥c/m to mTr G†G. This is a necessary scale of low detectability regardless of arbitrary top comparison. More generally the exact missed mass integral with kernel m/(m²+(1−m²)t²) is the right norm.

The genuinely local signed chirality is Γ=γ5(1−D), with H=γ5D Hermitian, Γ²=1−H², and {H,Γ}=0 exactly. On |H|≤s<1, Γ(1−H²)^−1/2 is a true involution and H couples its two chiral subspaces off-diagonally. Local signed density uses the difference of their diagonal masses, whereas R_s above uses their sum multiplied by inverse singular weights. Equality of the two local densities, or cancellation across nearby cells, supplies no lower bound on the **native off-diagonal singular values**. A physically meaningful alternative is an original pairing/observability inf-sup inequality
    ||v||² ≤C ||Q_b v||² + C/s² ||H v||²
on the actual low physical chiral subspace (or separately on its two normalized chiral halves). Apply it to physical singular vectors, weight by G†G, and s²≈m; after also bounding the high part it yields the same pressure conclusion directly with the seen top bound. It is an estimate of strengths of actual H transport, not of equality of chiral ranks. One sufficient concrete test is a genuine local orthonormal chiral decomposition with paired native H blocks, having diagonal blocks' least singulars ≥s and aggregate off-diagonal block norm <s/2 (or an analogous pairing after removing the already detected subspace). Path lengths and signed-density count do not imply these needed matrix margins.

The actual neutral slab construction in OVERLAP_INDEX_ZERO_THERMAL_NEAR_ZERO_MICROMASS.md has zero index and cV/β arbitrarily small modes, while rank P_b=O(V/b⁴). For b⁴≫β it necessarily misses cV/β of their **unsigned** trace, regardless of gauge covariance or cell-by-cell sign bookkeeping; this is only an admissible pointwise limitation, not an ambient estimate. Even exact pointwise q≡0 in the flat AP toron family does not give a physical spectral gap. The expected rooted missed density/top mass conditions above remain genuine unknowns. No B02 or score closure.

Exact spin convention check and replay: in Euclidean gamma representation γ1=σ1⊗σ1, γ2=σ1⊗σ2, γ3=σ1⊗σ3, γ4=σ2⊗I, take J=(γ2γ4)·complex-conjugation. γ2,γ4 are imaginary, γ1,γ3 real, and J commutes all four while J²=−1. Real adjoint shifts (including the actual AP sign) and true spin-diagonal Q_b inherit this. Any equivalent spin convention is reached by unitary conjugation. Replay check_OVERLAP_C14_GW_PRESSURE_DETECTABILITY_CRITERION.mjs verifies 4,805 exact Clifford and first-moment paired determinant assertions; the physical pressure normalization and local detector estimates are analytical.
