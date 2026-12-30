# Exact frame Schur diagnostic and sharp coherent-flat AP leakage

GPT-6 /root/944_ward_scope under Li Botao, 27 Dec. Research-only, no score or repo writes. Issue #908 ownership preserved. Follow actual auxiliary frame lemma D01-2-actual-auxiliary-frame-physical-inverse-square-dec27.md.

## 1. The exact Schur/Dirichlet form that measures leakage

Let actual G=B_r†B_r, E=1_{0<c≤aδ}(|D|), F=I−E on one original draw, λ>0 and Q=G(G+λaI)^−1. Block decomposition in E⊕F gives
S_λ=EGE+λaE−E G F (FGF+λaF)^−1 F G E,
E(G+λaI)^−1E=S_λ^−1 on Ran E.
This is an exact invertible matrix Schur complement, positive. More geometrically for v∈Ran E,
⟨v,S_λ v⟩=inf_{w∈Ran F} { ||B_r(v+w)||²+λa||v+w||² }.
Minimizing solves the high-block equation; no approximate row basis or altered law. Equivalently with B_F=B_r F,
S_λ=λaE+ E B_r† [λa(B_F B_F†+λa I_output)^−1] B_r E.
Thus merely showing EGE≳aE is insufficient: high-mode frame image may cancel the observed low-mode image. The Schur form is directly testable on actual fixed output arrays and low spectral vectors; target is distinguishability against all high modes.

Because 0≤Q≤1, (1−sqrt Q)^2≤I−Q=λa(G+λaI)^−1, hence
||(1−sqrt Q)E||²≤λa||S_λ^−1||. (1)
For sharp frame P=1_{G≥τ²a}, I−P≤(1+τ²/λ)(I−Q) gives
||(1−P)E||²≤(λ+τ²)a ||S_λ^−1||. (2)
These are sufficient geometric bounds, not replacements for energy-weighted leakage. If E is empty set both zero. All formulas on invertible or singular finite D support, no derivative of either spectral projector.

Important: at fixed λ and G≈aI on a correctly captured mode, (1−sqrt Q) itself is a nonzero constant, so demanding its unweighted operator norm squared O(1/y) is too strong even on perfect data. Separate regularization error on well-conditioned P: (1−sqrt Q)P is a contraction. Thus a E0||B_s K(1−sqrt Q)P E||²≤C/τ² from previous actual frame bound, and only genuine complementary (I−P)E remains. This avoids interpreting regularization artefact as physical leakage. A lower bound on the Schur matrix as strong as aλ y is neither available nor necessary if the captured part is handled separately. Exact weighted trace version is a E0 Tr[E(1−P)K†B_s†B_sK(1−P)E]; this, not operator (2) alone, is minimal for previous estimate.

## 2. Coherent-flat genuine B_r calculation

Use exact #937 independent_resonance/flat_cancellation.md blob 7f2c9a01dc188e46f8e4e67c6e6af938241a9891, head 401b93a46be8d11768580f10574b1cfeed9b24ca §§2–3. The literal weak coherent commuting flat raw-tree history is in the support, phase toron on every successive grid, same four AP signs, actual transported fourfold centered box and dilation, no clipping/repair change. This is not replacing B_r by generic interpolation. Write M=L^(N−r)=a_r/a (old fixed radix; common varying schedule analog uses exact composed centered digits where available), n fine side, m=n/M. Work in charged adjoint color Fourier block, effective momentum p including toron shift and AP sign. Coarse effective k=M p modulo 2π. Fine aliases p_l=(k+2π l)/M for l∈Z_M^4 (centered reps), principal l=0. From the actual history formula,
B_r v_{p_l}=b_l v_coarse,k,
b_l=√(Z_w/M) ∏_μ r_M((k_μ+2π l_μ)/M)^4,
r_M(p)=sin(Mp/2)/(M sin(p/2)).
The gauge phase convention can add unit-modulus phases, no effect on following squares; use coherent transported frame. Spin blind, same color sector. For |k|≤1, b_0 nonzero, and for each l_μ≠0
|r_M((k_μ+2π l_μ)/M)/r_M(k_μ/M)|
=|sin(k_μ/(2M))/sin((k_μ+2π l_μ)/(2M))| ≤ C|k_μ|/(1+|l_μ|).
At k_μ=0 aliases vanish exactly. Centered l ensures denominator bound; finite alias cutoff only reduces the infinite convergent sum. Therefore
R(k):=Σ_{l≠0}|b_l/b_0|² ≤ ∏_μ(1+C|k_μ|^8)−1 ≤ C|k|^8. (3)
Fourfold exponent gives eighth power in squared alias norm, no hidden volume factor.

In a fixed alias fiber G has rank-one color-spatial part with eigenvalue g=Σ|b_l|²≈Z_w/M=Z_w a/a_r on its row space P_full. Exact projection error of principal fine mode is
||(I−P_full) v_{p_0}||²=R/(1+R)≤C|k|^8.
For low physical height ξ=c/a and sufficiently small a_rδ, near-zero free overlap symbol gives c≈|p_0|, |k|≈a_r ξ; nonprincipal aliases have c_l≥c'/M. Thus only one low principal per alias fiber, and uniformly
||(I−P_full) E||²≤C(a_r δ)^8. (4)
This holds for the actual coherent flat toron history (including shifted soft mode), not arbitrary rough configurations. For ordinary flat all-axis AP without toron and δ below first physical mode there are simply no low modes; toron version is nontrivial. P_full equals sharp Pσ≥τ√a on the fiber if g≥τ²a, e.g. Z_w/a_r≥Cτ². Existing wave subpower is not a uniform lower bound, so state this condition. Regularized Qλ is scalar g/(g+λa) times P_full on that fiber. Consequently its squared leakage consists of R/(1+R) plus a regularization term ≤C(λ a_r/Z_w)^2; the latter is controlled on retained frame as §1.

## 3. Stronger actual flat weighted leakage using K and nested B_s

Flat overlap K_l is diagonal in fine Fourier with spin matrix, K_l†K_l=t_l²I. Near principal soft c, t_0≈1/(a ξ), whereas max_{l≠0}t_l≤C M=C a_r/a, since free symbol only vanishes at effective p=0. No Wilson doubler is treated as a Dirac zero. In a color/coarse Fourier fiber P_full is rank-one alias projection tensor identity spin, so
B_r K (1−P_full) v_{p0} = b_0 [K_0−Σ_l |b_l|² K_l/Σ_l|b_l|²] v_coarse,k.
The bracket norm ≤ [R/(1+R)] (t_0+max_nonprincipal t_l)≤C (a_r ξ)^8 t_0. Since B_s=B_{s,r}B_r, this identity survives the same actual nested coarse factor. In the coherent flat history that factor is spin blind and acts on each given retained color/coarse Fourier mode by scalar amplitude or zero in a fixed coarse alias map. Thus if it is nonzero the identical scalar multiplies leaked and original output B_s K v_p0; if zero both vanish. Therefore actual leaked amplitude relative to original on this principal fiber obeys
||B_s K (1−P_full) E_c|| ≤ C(a_r ξ)^8 ||B_s K E_c||, (5)
where for degenerate soft fiber groups use local spin/alias decomposition and summed squared HS versions. The RHS proportionality uses fixed coherent flat nested Fourier structure, not an arbitrary contraction on a non-invariant subspace. Relative squared energy ≤C(a_r ξ)^16. The low scalar spin matrix in full B_r K B_r† is also alias-dominated by |b_0|²K_0; alias relative norm ≤ R max t_l /t_0 ≤C(a_r ξ)^9, so in this exact flat coherent model no unfiltered cancellation occurs at a single coarse fiber when all components are retained. This last assertion does not contradict #937 separated contracted test which combines coarse components and complementary heights.

For fixed r, τ valid this proves genuine sharp height-weighted geometry on an actual admissible tame subset. But the general known normalized q energy bound alone still gives leakage estimate with y factor at fixed δ even with high powers δ; no exchange of limits. Very soft ξ≈1/y would enjoy extra y powers in (5), yet remaining physical ξ up to δ needs actual energy-weighted law. No conclusion about probability of these coherent histories, generic B_r approximation, or true full valence envelope.

## 4. Why rough-field extension remains open

Donor Wilson H admissibility gap is a local overlap locality statement, not physical low gap of D. General covariant-Laplacian form inequality pays plaquette rough eigenfunction-weighted error; typical bare plaquettes at scale 1/β are not smooth O(a²). Conditional histories select repairs on actual rough charts. No all-history Fourier alias rank-one identity or uniform physical low-mode approximation by actual B_r follows. Even geometric interpolation on a smooth fixed physical resolution typically leaves error depending on a_r, not enough to absorb y in fixed-r limit unless supplemented by physical energy or concentration. Need actual weighted Schur/frame leakage theorem or direct signed projected cancellation, not assume the smooth-flat estimate on rough fields. This note supplies exact testable Schur form and coherent literal B_r bounds but does not close D01.2 or claim numerical grade.