# Quantitative original full-Haar magnetic marked-state lower (β8 N18/N36)
Full Wilson–Majorana AP, periodic/no-screw, βW=8; N=18 or 36 with original t=N/3 and |m|≤η=1/(12 N^4). Actual complete, normalized χ_B row source, same positive physical Z. Source pins and exact initial Haar CAR witness in /tmp/ward-beta8-full18.XqdCJ0/FULL.md. This proves an absolute strict lower, not a measured physical state, useful D sign, or numerical slope size. No sampling/GPU/publishing.

## Volume-independent quantitative native Wilson weighted seed
For one original lower spin (annihilation) row, a_B(U) is the k_space=0 magnetic clover canonical CAR row. In the lower two-spin representation the 3 spatial Clifford bivectors satisfy M_i M_j^*+M_j M_i^*=2δ_ij I. All clover coefficients are real, so pointwise ||a_B(U)Ω_top||²=(1/Vs) sum_{x,plane,a}|F_plane^a(x)|² exactly. This is stronger than a triangle on coherent rows and uses all 3 planes. Its unweighted full Haar expectation is the independently proved 9/4.

Consider the true original one-spatial-slice Wilson weight v=exp[−8Σ_spatial(1−tr U_p/2)]. In one plane clover pick an exclusive link in one of its four loops. Conditional on every other link, that loop quaternion Q is an orthogonal left/right/inversion transform of the chosen Haar link. Its Gibbs density under v is exactly proportional to exp(κ n·Q), κ≤32, because that spatial link belongs to 4 elementary spatial plaquettes, each linear in quaternion coordinates with unit coefficient. The other 3 loops in this same marked clover are fixed. Let A(κ)=E(Q·n). For κ>0 tangential variance along each of 3 tangent coordinates is A/κ: Haar rotational integration by parts gives E Q0=κ E Q1² in axis frame. Consequently A'=1−A²−3A/κ. Compare g=κ/(κ+4): at a contact A=g the RHS minus g' equals 5κ/(κ+4)²>0, and A=κ/4+O(κ³)>g near zero. Hence A/κ≥1/(κ+4)≥1/36 globally; κ=0 has 1/4 by Haar. Any rank-3 imaginary-part projection intersects the 3-dimensional tangent space in dimension at least 2, so its covariance trace ≥2/36. Adding the deterministic three other loops can only increase second moment over covariance; clover factor 1/2 gives E_v |F_plane(x)|²≥1/72. Thus actual FULL spatial Haar weighted seed
  ∫ v ||a_B Ω_top||² / ∫ v ≥1/24.
This is for the original positive spatial Wilson factor of the matched top Fock matrix element, not the physical thermal average or an external Pf substitute. No link is frozen as a law; the temporary local conditional proof was integrated over ALL other links.

## Exact physical scale bridge
Set φ0=Ω_top gauge-constant and φ1=(2/3)a_BΩ_top, both unit physical vectors (Gauss singlet), using the full Haar 9/4 norm. Original K acts exactly as κ0=λ0^(3Vs) on φ0, κ1=κ0(λ1/λ0)^4 on φ1: each clover term is fundamental Wigner degree 1 on its 4 distinct links and constant on the rest, including orientation dual, and angular diagonal K does not touch Fock variables. Native middle P_B(U)=v a_B F(U) in complete original A_B=M K P_B K M. Top component of FΩ is exactly Ω; higher holes are orthogonal. Thus
  <φ1,P_B φ0> = (2/3)∫v||a_BΩ||² ≥ (1/36)∫v ≥ (1/36)e^(−24Vs),
where Jensen for the actual spatial action uses Haar mean tr U_p=0 and 3Vs plaquettes.

Uniform Fock bounds at physical finite cutoff: write F=L det B Γ(B^-1)L*, B spectrum [1−η,7+η], skew canonical pairing norm ≤3. Pair factorization over 3Vs nilpotent annihilation pairs gives ||L^±1||≤4^(3Vs), hence
  μ=inf vF ≥ e^(−48Vs)(1−η)^(6Vs)4^(−6Vs) > 2^(−84Vs−1),
  C_F=sup ||vF|| ≤[4(7+η)]^(6Vs)<2^(30Vs).
Use e<2^(3/2) and 1−6Vs η≥1/2. M invertible, so testing M^-1φ0, M^-1φ1 costs product of norms ≤μ^-1. Scale θ=[4(7+η)]^(6Vs) κ0 and X=T/θ (0<X≤1). Since A_B=T Ô T with Ô=M^-1P_B M^-1, the normalized complete source A=X Ô X=A_B/θ² has norm
  ||A||_HS ≥ μ κ0 κ1 <φ1,P_B φ0>/θ² > a=2^(−(180Vs+9)).
Here λ1/λ0=I2(8)/I1(8)>4/5 by exact Bessel partial-tail arithmetic; all volume normalization κ0 cancels. Moreover ||Ô||=||F^-1/2 a_B F^1/2||≤sqrt(12/(1−η))<4 via pointwise true Clifford row norm (each plane clover |F|≤2) and relative CAR row. No source cutoff.

For spectrum control, T=MKM is nonzero-isospectral to K^1/2 M² K^1/2≤C_F K; min-max plus full unprojected kinetic trace bounds Tr_phys X² ≤ S=2^(33Vs/2). Specifically the normalized pure kinetic sum over one spatial link G2=Σ(l+1)^2(λ_l/λ0)^2<11<2^(7/2) via finite rational Bessel terms and tail (actual upper 10.82010523...), and Fock dimension 2^(6Vs). Therefore original Z'=Tr_phys X^N≤S.

## Nonlocalized positive pair certificate
Choose r=a/(8 sqrt(S)) and project to x_i≥r. Left low contribution ||P_lo A||²_HS≤r²||Ô||² Tr X²≤16 r² S; likewise right. The union is bounded by their sum (both-sided intersection need not be identified). Thus the positive full source weight in retained pair sector is ≥a²/2. Each original ordinary power pair weighs x_i^(N−t−2) x_j^(t−2)≥r^(N−4) there; both actual time orientations satisfy same bound. The true complete normalized magnetic reflected norm, including this row and other nonnegative rows, is therefore
  U_B(t) ≥ r^(N−4) a²/(2S).
Exact replay gives >2^(-17566171) at N18 and >2^(-298622131) at N36 (logs roughly −5.288e6 and −8.989e7 base 10). This is a genuinely quantitative matched true full-law bound, but vastly too small for B08 source dominance or useful measured H_BB scale. The local >=1/24 applies to the Wilson-weighted top seed only and must not be quoted as thermal U_B. No support conditioning, no absolute Pf sign needed, no evaluation of numerical physical U_B/H_BB. Reproduce python -W error -B check.py.
