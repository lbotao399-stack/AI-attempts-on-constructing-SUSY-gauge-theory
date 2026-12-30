# Exact projected stationary primitive soft jets, arbitrary fixed L,J,κ

Research-only, ideal complete stationary source model under previously pinned admitted hypotheses. No physical NLO or full stationary endpoint sign. This replaces uncertain numerical primitive T2/U1 jets in the older age second-coefficient memo. Convention Cν=PP γν PM/2, T_abcd=Σ Γ_{ji} Cb_i[a,b] Cf_j[c,d], harmonic T0=κ^-1 Σ Cν⊗Cν. All momenta are centered, source gauge link coordinates midpoint phases unless explicitly stated.

## 1. Hard aliases disappear at required jet orders

Primitive centered residue exact formulas R_l=L^-2(w_l D_f^-1 U+M_l R0), Rz_l=L^-3[w_l D_f^-1 Z+(w'_l D_f^-1 U+M'_l R0)Γ], R0=−2iγ_e from Rectangular/Tree/Running and previous stationary soft residue note. For l≠0, w_l order≥4 zero at p=0; w'_l order≥3. Thus unknown stationary hard U,Z cannot enter C_l′/C_l″ or mixed Delta C_l′. Also transverse hard gauge column Q_l has order J≥6. The hard leading graph in origin link convention is C_l′(p)=−i M_lν(0) PP γp PM/(2L²), using Q_p PM∼−i PPγpPM/2 and R0 PP H'_e=PM.

Exact root cancellation: at k=2πl/L, let m=# nonzero coordinates. Spin path M_lν(0)=−1/[m(e^{ikν}−1)] for ν among hard axes, zero otherwise, since factor w(k)=0 on each hard direction and ν must be earliest such direction in uniform coordinate order. Root gauge ψ_l uses patch box U(k)=1/patch on hard coordinate (or same signed scalar for all hard coordinates, cancels below), W(k)=0 there, U=W=1 on soft. For hard ν, ψ numerator from coordinate-order average is (1/m)[(1−U)Σ_{j=0}^{m−1}U^j+U^m]=1/m. Thus ψ_l=−M_l exactly. At soft ν both vanish by symmetric derivative. In alternate root-corrected conditional Gaussian, Q_l=q'ψ_l/L²+O(p^J) and row_l=q'†Q_l/|q'|²→ψ_l/L². Principal r=L² q(p/L)=i L p+O(p²), principal Cν/L, hence row_l Σ rν Cν/L=i ψ_l PPγpPM/(2L²), exactly cancels hard C_l′. Same backward sign. This is a combined-source/root-fixing identity, not analyticity of arbitrary alternate quotient. Effective hard C_l=O(p²); hard finite covariances then enter T only order≥4, hard transverse cross cov order J and none at T2. Root longitudinal high components have been absorbed into principal phase as in exact conditional tree relation. Thus projected T2 can be computed solely from soft principal block. Mixed U1 similarly only principal because C_l(0)=Delta C_l(0)=0 on hard aliases.

## 2. Principal Gaussian gain, exact to quadratic

Let η=1/L, s=|p|², k=p/L, c0=(1−η²)/12, a_g=Jc0/2, d=c0/2. Midpoint phase change absorbs e^{i(L−1)kν/2} from straight line. Principal unrooted Q diagonal factors L^-1 B_L(k)^J B_L(kν). Since B_L(k)=1−(L²−1)k²/24+O(k⁴), and ψ0(k)=−iJ(L²−1)k/24+O(k²) by patch-root cancellation at first derivative, rooted q'ψ term adds a_g ppᵀ/L. Therefore principal Q0=L^-1[I−a_g(sI−ppᵀ)−d diag(p²)]+O(p³). This also gives exact midpoint gradient Ward to cubic. With K0(k)=k²I−kkᵀ+O(k⁴) from stationary gauge H(0)=I, after hard root shift as §1 principal conditional covariance is (K0+κQ0†Q0)^-1 to this order. Hence
 Γ00=L²/κ[I+(2a_g−κ^-1)(sI−ppᵀ)+2d diag(p²)]+O(p³),
 A0=κΓ00 Q0†=L[I+(a_g−κ^-1)(sI−ppᵀ)+d diag(p²)]+O(p³).
Hard transverse coupling O(p^J) and hard effective graph zero through first order justify ignoring their contributions to projected T2, but not dropping them at generic momentum.

## 3. Exact projected stationary source transfer

Let B_bg(p)=P+ C_bg(p,0) P− for stationary background gauge derivative, vector of gauge ν. Write B_bg=B0(I+Bcal(p))+O(p³), B0 columns Cν, Bcal quadratic (proper inversion ensures no linear in midpoint convention). For fine graph complementary to H_f, upper B_f, lower Y=−(X_f†)^-1 B_f from graph orthogonality. With D_f^-1=I+K_f, R_f=2i D_f^-1Γ δℙ_f γ_e, and H'_e=iΓγ_e/2, get R_f PP H'_e=−D_f^-1Γ C_bg. Its lower block is −(1+1/v_f²) X_f B_f. Also P+ Q_c PM=−X_c†/(1+v_c²), and R0 PP H'_e=PM. Thus exact principal projected transfer
 Bprim = L^-2 X_c†/(1+v_c²)[w(1+1/v_f²)X_f B_bg(k)−Mν PM].
Parallel X_c,X_f free spin poles: X_c=−2i PMγpPP/s*(1−s/3+...), X_f=L X_c*(1+(1−η²)s/3+...). w=1−(1−η²)s/6+..., (1+v_c²)^-1=s/4*(1+5s/12+...), 1+v_f^-2=1+η² s/4+.... Their scalar product L^-2 w X_c†X_f(1+v_f^-2)/(1+v_c²)=L^-1[1−c0 s]+O(p⁴). Path Mν=i(L²−1)kν/6+O(k²), giving +2c0 pν Σ_i p_i C_i/L. Hence
 Bprim=L^-1 B0[I+Bcal(k)−c0 sI+2c0 ppᵀ]+O(p³).
For backward B_b^bg=−H'_e PM R_f† PP X_f†/(1+v_f²), solve H'_e PM R_f† PP=−(1+v_f^-2) B_b X_f. Backward transfer has scalar X_f X_c† equally and path +bar M X_c† matching forward −X_c†M at quadratic since M leading pure imaginary; H'_e PM R0† PP=−PP. Thus exact same quadratic recurrence for both forward/back in midpoint convention; no arbitrary adjoint assumption.

Stationary B_bg=Bprim A0, hard mean terms negligible as §1. Since Bcal(k)=η² Bcal(p),
 Bcal(p)=[(a_g−c0−κ^-1)sI+(2c0−a_g+κ^-1)ppᵀ+d diag(p²)]/(1−η²).
Project T from Bprim Γ Bprimᵀ. Its rank-four second derivative coefficients in Cμ⊗Cν basis, where T_{ij}^{(2)}=a δijδμν+b(δiμδjν+δiνδjμ)+c δ_{i=j=μ=ν}, are EXACT
 a=(J−2)/(6κ)−2(1+η²)/(κ²(1−η²)),
 b=(4−J)/(12κ)+(1+η²)/(κ²(1−η²)),
 c=1/(6κ).
Indeed coefficient of sI in quadratic T is κ^-1[(J−2)/12−(1+η²)/(κ(1−η²))], coefficient of ppᵀ κ^-1[(4−J)/12+(1+η²)/(κ(1−η²))], diag coefficient 1/(12κ); second derivative doubles s and diag coefficients, and ppᵀ derivative gives the two distinct deltas. Therefore half directional T2(u,u)=(a/2)s ΣCν⊗Cν+bΣuμuν Cμ⊗Cν+(c/2)Σuμ² Cμ⊗Cμ. T1 offdiag projection zero; cross blocks universal from graph constraints P− C_f′=−H′ C0, C_b′ P+=C0 H′, i.e. D_f,i=(i/2)PMγ_i PP Cν/L, D_b,i=−(i/2)Cν PMγ_i PP/L, T1_i=κ^-1 Σ[-(i/2)Cν PMγ_i PP⊗Cν+Cν⊗(i/2)PMγ_i PP Cν].

## 4. Exact inherited mixed U1

Let α=(L²−1)/6. U0ν=iγνγ_e. Stationary Z1 recurrence principal uses w'_e=−2α k_e, M'_ν=2iαδνe, D_p K_f→L I. Thus (1−L^-2)Z1=(2α/L²)[−p_e U0ν+δνe iγpγ_e]Γ; exact Z1=(1/3)[−p_e U0ν+δνe iγpγ_e]Γ. Substitute into primitive Rz0:
 Rz0=(2/(3L))[−p_e γp γν γ_e/s +δνe γ_e]Γ.
Forward direct projected Delta C term Q PM Rz PP H'_e=(1/(3L))[−p_e Cν+δνe Σ p_i C_i]. Flat Z0=(i/3)p_e PPγpPM+O(p³), and B=H PM R PP H'_e∼ i PMγpγνPM/(L s); correction −Z0 B adds +2p_e Cν/(3L). Thus Delta C_f,1=(1/(3L))[p_e Cν+δνe Σ p_i C_i]. Backward using Rz† gives identical direct projected term, B_z=H PM ZK PP H∼−(2/3)p_e PM makes −C_b B_z same correction. Hence U0=0 exactly, and U1 directional tensor κ^-1/3 Σ [p_e Cν+δνe Σ p_i C_i]⊗Cν (left), transposed on right. In vector indices i=momentum, e=axial direction, μ,ν=C labels: U1_L=(δie δμν+δiμ δeν)/(3κ), U1_R=(δie δμν+δiν δeμ)/(3κ), no epsilon or further invariant.

These formulas agree with numerical actual active-tree jets in prior scripts for L3,J6 κ=.5,1,2 and J8 κ1 (coefficient residual≤1.6e−4 at h=.001). They no longer require numerical free U/Z second derivative approximation or hard stationary evaluations. Conditional only to exact stationary donor harmonic, covariance and proper-spin source definitions already cited. Actual all-angle primitive stationarity/young ages and native full reader transfer distinct. No physical κ correction inferred.
