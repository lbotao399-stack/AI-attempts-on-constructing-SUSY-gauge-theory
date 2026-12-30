# General nonzero coarse p interval certificate: exact Woodbury and 2×2 Schur

OpenAI GPT-6 Dot /root/945_scope_review Dec27 UTC. Same finite ideal Gaussian Nc=3,L=3,J=6,m=5,κ=1, fine AP9^4; external soft momentum zero, profile e1. No score, repo writes, native/physical/BZ claim. Exact scalar Cl5 q′ interval code and projected graph factor from np-index-axial-certified-full-p1000-dec27.md. Generalizes to arbitrary nonzero coarse p, retaining complete literal covariance including principal longitudinal gradient. First full p1011 block certified all aliases.

## Actual covariance, low rank
For p=2π bits/3, bits_i=0 or1, fine aliases k_l=(p+2π l)/L. Mark active gauge/flat spin support I={l:l_i=0 when p_i=0}. At inactive alias b_L(k_i)=0, hence Qr transverse diagonal vanishes, flat S0 vanishes. Qr exact native rooted Gaussian linear reader from prior alias note: Qr_l=L^-2 diag(w_J(k_l) e_i,L(k_l))+L^-2 d′(p)ψ_l, where e is finite forward geometric sum and ψ equal average over all orders of [∏_{before} U_j][(U_i−W_i)/(e^{ik_i}−1) ∏_{after} W_j − (U_i−1)/(e^{ik_i}−1)], U centered patch side55 average, W=b_3^6. Zero-wave divided difference exactly zero by evenness. No root approximation.
Let Gt_l=(I−g_l g_l†/Δ_l)/Δ_l, g_l=e^{ik_l}−1, Δ_l=||g_l||². Project coarse transverse A_l=P′_T Qr_l, only active support. K=I+Σ A_l Gt_l A_l† (κ=1), exact 4×4 inverse. For rank-two skew-pivot source x supported one literal alias t, x in exact transverse range Q'^T, r†x=0 with r=9g_0 at principal. Thus T†x=x, rr†x=0. Compute u=x/Δ_t; if t active, z_l=δ_lt u−Gt_l A_l†K^-1 A_t u on active support, else z_t=u. Full quotient covariance image is Cx=z−r (g′†Σ Qr_l z_l)/||g′||² at principal. The latter gradient is **retained**, not dropped. Structural support active∪{t,principal}; no numerical cut. Use both rank-two pivot sources, f(x±iy) raw directional responses. The denominator pivot interval excludes zero.

## General exact sparse axial graph formula without dense inverses
The projected Schur formula from full p1000 note remains valid for *any* gauge amplitude v on these aliases, since external coarse0 S0 has only central fine0 independent of p. All S2 and Wilson H2 projected terms cancel exactly; full first path derivatives retained. For b=±, set P_b,l=P_f positive projection at q_{b,l}=(b p+2πl)/L. For H1 gauge wave bk_j, associated intermediate alias l=bj; compute
Pin_l=P_b,l^- H1 P_-/(1+e_l),
Pout_l=P_+ H1† P_b,l^+/(1+e_l),
P2_l=P_+ H1†(P_b,l^-−P_b,l^+)H1P_-/(1+e_l).
Direct P2 sum over all support (distinct aliases cannot return exactly to central fine0 under ± waves). First path scalar λ_b=S1[b,0] at fine0 and η_{b,l}=S1[0,b] at q_{b,l}, for full sums across all gauge support. Exact path coefficient formula from p1000 note, 24-order average reduced to eight subsets of preceding axes per μ with multiplicity |before|!|after|!/24. All alias sums retained.
Flat spin f_l=L^-1/2∏_μ b_3(q_lμ)^5 on active set, zero elsewhere. Flat coarse H_b uses r=Σ_l f_l² sin q_l/(ω_l+w_l), same actual graph formula. Write C_b=1−H_b, d_l=(P_b,l)_{++} scalar>0 for p≠0, a=(C_b)_{++} scalar ≥0. Rectangular Z_b has upper fine+ block Z_TT=diag(d_l I₂)+F a F†, F_l=f_l I₂; top/bottom K_l=f_l[(P_b,l)_{+-}+(C_b)_{+-}], bottom B=Σ f_l²(P_b,l)_{--}+(C_b)_{--}. Woodbury exact 
Dtilde^-1 V_l=V_l/d_l−α f_l/d_l Σ_m f_m V_m/d_m, α=a/(1+a Σ f_l²/d_l).
Compute Ktilde=Dtilde^-1 K, Schur S=B−Σ K_l†Ktilde_l, 2×2 interval inverse. No gap fitting, pivot lower check both core inverse and gauge inverse.
At each b set T_f,l=√3 Pout_l, T_c=√3 conjλ_b P_+ C_b; X_l=(T_f,l+f_l T_c)[:,upper], X_B=(Σ f_l T_f,l+T_c)[:,lower]. V_l=√3 Pin_l+3 conjη_l P_b,l P_-, Z_l=V_l[upper,:], Z_B=(Σ f_l V_l+√3 λ_b P_-)[lower,:]. Then X G Z equals
Σ_l X_l Ztilde_l + (X_B−Σ_l X_l Ktilde_l) S^-1 (Z_B−Σ_l K_l† Ztilde_l),
Ztilde=Dtilde^-1 Z. All nonactive, non-gauge-support aliases have exactly X_l=0, f_l=0, no Schur feed, so only union active and gauge support needed for η and spin sums. Final
Y2=Σ_b [3 Σ_l P2_l +6√3 Σ_l conjη_l Pout_l P_-−2 X G Z].
Raw f(v)=−tr(γ1,+−† Y2,+−)/6. Gauge covariance and spin graph exact dimensions 4×4 and 2×2 inverse irrespective alias size, no eigensolver. Interval arithmetic with exact rational trig from principal note.
The q' rank2 skew midpoint pivot formula yields trace −[f(x+iy)−f(x−iy)]/(2 pivot), where x,y contain full explicit covariance images. Orbit grouping: permute transverse axes (0,2,3) having equal coarse bits, reflect axes whose bits=0, profile sign reflection if profile bit=0; if p≠0 no other sym assumed. Source pseudoscalar and raw axial transformations multiply to positive invariant weight.

## p1011 complete block
p bits=(1,0,1,1), all transverse nonzero, profile bit0. 20 symmetry reps, weights sum81. Active support 27; inactive literal source support selected alias plus actual principal gradient (2). Full all 81 alias q' intervals max width3.3827e−16. Every trace interval negative; largest upper -2.0225086063128623e−10, strongest lower -0.019519060770498874. Entire full trace [-0.03335178878602754,-0.03335178878600526], individual p per input color [-1.2708348112340932e−6,-1.2708348112332444e−6]. Earlier independent dense all-direction numerical eigen reference -1.2708348112336686e−6. Full run 36.7s after setup. Selected inactive alias (-1,-1,-1,-1) interval [-1.263476078031091e−5,-1.2634760780299879e−5]; independent dense actual covariance pivot direct -1.2634760780305376e−5, explicitly verifying principal-gradient handling.

## Files
local certificate directory; PKEY=1011, all scripts local. SHA256:
433940d01d4cb00eb426787951694f60b3bf9488fc810f586900c1e351948a3b cert_graph_generic_p_fine9_dec27.py
056b9b951d38000edfbc4da8ae10049f889f101d2c0e5b36fefd4505a9eda2df cert_q_scalar_clifford_generic_fine9_dec27.py
982ea6303bf06f25121b5020607cd27f3b30fa2f1dde7652408f72bcf62766e8 cert_q_scalar_clifford_p1011_dec27.py
96290bdb9e22a2f9519da5043f8c2c65a8d8d106fc81716735d2f268e0b09c71 cert_q_scalar_clifford_p1011_bounds_dec27.npz
b9770a67a86b9aad493db4a62f00f8d3937997133d6cb9420ebe092f0045a0c1 cert_graph_generic_p1011_dec27.log
702ac3857ead93c49b6efcd3ae80c718ac7fafd0d310b3eac10ffa403096f16d cert_graph_generic_p1011_bounds_dec27.npz
673c397850ca7cbcce62ead5ceaf0d36f339fded753a8719b1c5347374ef00a5 check_fine9_skew_pivot_selected_dec27.py
04f157d330e9a7c8ff03d36c2587895026a45ad94e86edb0fddc6ffb8b8c85d9 check_fine9_skew_pivot_p1011_0.log

Remaining nonzero p1010,p1100,p1110,p1111 and p0000 runs launched; do not claim full coarse grid until they pass. p0000 uses exact separate selfinverse mixed-fiber normalization and no active nonprincipal gauge reader, no Woodbury with d_principal=0.
### Direct pointwise midpoint gauge-gradient nullity from scalar determinant
The scalar Clifford formula also proves exact gauge nullity without relying on finite off-grid gauge Ward analytic continuation. For first ordered vertex at θ=ℓ−k/2, sum over μ of 2 sin(k_μ/2) v_μ(θ)=h(ℓ)−h(ℓ−k), by trigonometric difference identities including Wilson scalar component. This replaces the vertex determinant column by a linear combination of h_in and h_mid, so each loop integrand is zero. Reversed ordering same with h(ℓ+k)−h(ℓ). Thus real skew A(k) has exact midpoint gradient null vector 2 sin(k/2), rank≤2, independent of external discrete or off-grid derivative argument. Link phases convert to ordinary lattice gradient, justifying covariance range simplification exactly.