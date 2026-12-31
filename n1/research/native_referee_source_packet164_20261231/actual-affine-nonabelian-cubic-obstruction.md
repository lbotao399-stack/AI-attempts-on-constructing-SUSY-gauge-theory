# Actual minimizing predictor: nonabelian affine local cubic curvature-energy excess (Dec31)

This is a literal original §7.1 analytic minimizing branch calculation (primary November 6ca21d9), fixed odd L≥3, actual centered J-fold box probability w, J≥4, unique analytic rooted frames on centered patches. It obstructs an attempted *single-orientation near-sharp Jensen* nonlinear improvement; not a counterexample to total physical energy contraction or a mass-gap result. Companion coherent commuting cancellation and actual intrinsic covariance notes.

Work in a contractible enlarged lattice-cover patch containing all actual frames/bond paths for coarse plaquette ij based at root r=0 and every sampled z. Fix antisymmetric su(2)-valued tensor F_{ab}=-F_{ba}, potentially noncommuting between orientations, and raw fine links
    U_μ(x)=exp(ε A_μ(x)),  A_μ(x)= (1/2) Σν F_{νμ} x_ν .
On this fixed patch all links and plaquette chords tend to identity as ε→0, so actual complete minimizing tests pass; extend fine array arbitrarily outside the patch (e.g. smooth enough on required margin), no global constant-curvature claim. Actual fine plaquette log has linear part εF_ij but second-order nonabelian terms. Lie norm is invariant real norm fixed by primary; for unit quaternions use [i,j]=2k.

1. Actual first rooted frame. Expand unique analytic frame
    log h_{r,r+z}=ε u_r(z)+ε² v_r(z)+O(ε³), u_r(0)=v_r(0)=0.
At order ε stationarity of §7.1 sum over all x' in centered patch and coordinate-order permutations is
    u_r(x−r)−mean_{x'} u_r(x'−r) + mean_{x',π} P_1(x,x';π)=0.
Root equation follows too: stationarity at other sites + antisymmetry of orientation reversal gives sum=0, so at root no independent missing equation. Here P_1 is literal oriented coordinate-path sum of A; for affine A and averaged permutations, each distinct coordinate pair order has probability 1/2, giving Eπ P_1=(1/2)Σ F_{νμ}x_ν x'_μ. Same-axis displacement derivative A_μ independent of x_μ. Since patch mean x'=r, E P_1=−(1/2)ΣF_{αμ}r_α z_μ. At root it is zero, so mean u=0, and exactly
    u_r(z)=(1/2)Σ F_{αμ} r_α z_μ .
This derivation uses real linear variation of exact chord objective (k(exp X)=X+O(X³)); no computation or omission of the unknown second frame v.

2. Actual coarse positive bond μ, a=L e_μ. Straight fine connector path at offset z has log ε(P+B) exactly because A_μ independent coordinate μ, with P=(L/2)ΣF_{νμ}r_ν and B=(L/2)ΣF_{νμ}z_ν. First frame u=u_r(z), terminal u_{r+a}(z)=u−B. Thus connector log by ordered BCH of h_r, path, h_{r+a}^{−1} is
    ε(P+2B) + ε²(v_r−v_{r+a} + C) + O(ε³),
    C= (1/2)([u,P+B]−[u+P+B,u−B])
      = [u,P]+(3/2)[u,B]+(1/2)[P,B].
All terms refer to same actual connector, no independent endpoints. Actual chord minimizer on weak branch is quaternion normalized mean E_w X /||E_w X|| (§7.1). To second order its log is the mean of connector log coefficients: exp εL contributes scalar −ε²||L||²/2, normalization only scalar, imaginary component ε E L+ε² E M and log correction starts third order. Hence
    log Q_μ(r)= ε P + ε²(ψ(r)−ψ(r+a)+ E_w C)+O(ε³),
    ψ(r)=E_w v_r(z),
since w centered, E u=E B=0. Crucial: ψ is SAME for every direction μ by actual full patch/weight w; second-frame average cancels in ordinary coarse curl (do not assume v=0). Terms from smooth gauge/root choices at quadratic are all captured by this exact common gradient. E z_ν z_μ = σ²δ_νμ, σ²=J(L²−1)/12. Therefore
    E_w C=(3L σ²/8) Σ_{α,k} r_α [F_{αk},F_{kμ}].

3. Coarse q based at origin i,j. Linear Q links P equal straight root transport, so their signed loop logs are multiples of F_ij (P_i(0)=P_j(0)=0, P_j(L e_i)=(L²/2)F_ij, P_i(L e_j)=−(L²/2)F_ij). Thus second-order BCH commutators of these four linear logs vanish. Reversed coarse bonds use exact inverses. Curl of ψ gradient cancels, and curl of E C gives
    log Q_ij(0)= ε L² F_ij + ε²(3L² σ²/4) K_ij + O(ε³),
    K_ij=Σ_k [F_{ik},F_{kj}].
Signs: derivative in i of C_j minus derivative in j of C_i; [F_jk,F_ki]=−[F_ik,F_kj], hence factor2. Exact small-field Taylor at fixed L.

4. Compare true positive weighted fine face energy, not a linear model. For fine face ij at x, let A=A_i(x), B0=A_j(x), s=F_ij/2. Its ordered four linear link logs are A, B0+s, −A+s, −B0. Thus log U_ij(x)= εF_ij + ε²([A,B0]+(3/2)[A+B0,s])+O(ε³). The latter bracket has zero pairing with F_ij by invariant inner product; no omitted gauge transport matters because chord energy is invariant (even if all free leading Fs parallel-transported to same root). Let E_face average over actual z with w(z), and s_i,s_j∈{0,…,L−1} uniformly, x=z+s_i e_i+s_j e_j. This is normalized Q2 row /L². For the energy cubic half coefficient,
    E_face <F_ij, [A_i(x),A_j(x)]> = −(σ²/4) <F_ij,K_ij>.
Indeed E z_k z_l=σ²δ_kl. Terms with s_i,s_j give either zero factor (A_i has no x_i, A_j no x_j), or brackets of two multiples of F_ij, or a bracket with F_ij itself, all zero after pairing. Mixed z,s averages zero. F_{ki}=-F_{ik} gives minus sign. Real chord r(exp X)^2=||X||²+O(||X||⁴) at fixed normalization. Consequently exact asymptotic **single-orientation local** excess:
    L^{-4} r(Q_ij(0))² − E_face r(U_ij(x))²
       = 2 ε³ σ² <F_ij,K_ij> + O(ε⁴).
Leading ε² terms equal. Choose F12=i,F23=j,F31=−k (others zero), so K12=[k,−j]=+2i and inner product positive. For actual L=3,J=4, σ²=8/3, with unit quaternion norm <i,i>=1, cubic excess coefficient 32/3>0. Every actual weak branch passes for small ε. This is stronger than arbitrary quaternion toy and independent of U13 disjoint f,g zero-face counterexample: the original *same-orientation normalized actual energy row* can increase at order ε³. All common transported fine ij curvature vectors have same εF_ij leading (every local transporter 1+Oε), so local Jensen variance of these vectors is only O(ε⁴). Hence a bound of this excess by C times that orientation variance deficit, uniform as ε→0, is impossible. A regular proof must use genuine other-orientation contributions, local curl telescoping in actual summed metric, or additional positive normalization/source.

Scope: Does NOT prove global total sum ∥r(Q)∥²>∥r(U)∥² on a whole torus: affine noncommuting local field not globally uniform periodic, and cross-orientation/neighbor/source boundary effects can compensate. Does not show original one-step C_L bound fails. It proves an explicit actual accepted weak minimizing branch local defect and rules out a proposed single-orientation Jensen-only rescue. No all-depth physical probability or score. 

Rational source `/tmp/b1_actual_affine_nonabelian.py` SHA256 4cd969420ff91092d3d04ec54ef1f5b20c679577373fb67943e1c0469e6bd9cf, EXIT0 PASS. Checks 40 exact coordinate-order path averaging identities, eight roots × four directions exact BCH connector residual, normalized weighted face cubic. First uniform L3 check σ²=2/3 has fine half −1/3, coarse half +1, excess 8/3. Actual J4 centered convolution exact degree2 cubature matches moments σ²=8/3, fine half −4/3, coarse half +4, excess 32/3. This is an independent finite coefficient guard, not a proof of analytic frame stationarity beyond above derivation.

Independent U13 peer narrow ACCEPT all frame/BCH signs at 01:21. For the same example K23=2j, K13=2k, each pairing positive; hence sum of the three nonzero orientation excesses at ONE actual root is also positive order ε³ while sum of within-orientation transported local variances is O(ε⁴). Zero fourth-direction orientations contribute only O(ε⁴). This rules out purely local sum of separate-orientation Jensen variance deficit rescue, not global torus sum: cross-root telescoping or genuine cross-orientation covariant integrability/variance source could compensate.
