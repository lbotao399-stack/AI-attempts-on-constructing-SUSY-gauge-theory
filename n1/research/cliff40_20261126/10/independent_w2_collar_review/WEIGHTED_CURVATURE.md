# Weighted plaquette curvature in an actual noncommuting Wilson section

This is a deterministic sufficient orientation domain, not an estimate of the probability of the domain under Wilson measure. It uses the original AP temporal and periodic spatial covariant shifts as in #53, e0e4f72639e84002fb0f0be4a149721ce29d8c09, wilson/ward_ensemble/ward_sample.py. No simulation, full gauge integration or Ward tuning is claimed.

Write T_mu for the adjoint unitary shift, F_mu=I−T_mu, W_mu=I−(T_mu+T_mu*)/2, B_mu=(T_mu−T_mu*)/2, W=sum W_mu, and K=sum gamma_mu B_mu. Then D(m)=m+W+K and B_mu*B_mu=2W_mu−W_mu². For a pair mu<nu, choose signs sigma,tau in {−1,+1}; define z=x+sigma e_mu+tau e_nu and d_{mu,nu}^{sigma,tau}(x)=||R_oriented_plaquette(x; sigma mu, tau nu)−I||_op. This is the defect of the underlying positive plaquette up to inverse/conjugation. Both ordered covariant shift products take the field at z to x; their difference has local norm d at x. The AP seam cancels around each plaquette.

For every vertex v define

    V(v) = sum_{mu<nu,x,sigma,tau} (3/8) d^{sigma,tau}(x) [1_(v=x)+1_(v=z)]
         + sum_{mu<nu,x,tau} (1/4) d^{+,tau}(x)
                          [1_(v=x)+1_(v=x+e_mu)+2 1_(v=x+e_mu+tau e_nu)].

All site additions are modulo N. Each positive plaquette occurs four times in the first oriented sum (one corner per sign pair), giving 4*(3/8)*(1+1)=3. Each occurs twice in the second sum (the two corners with positive mu leg), giving 2*(1/4)*(1+1+2)=2. Therefore exactly sum_v V(v)=5 sum_positive_plaquettes d(P). These multiplicities refer to oriented link cells even when periodic coordinates coincide on small tori.

Derivation: in D*D the two distinct-axis [W,K] terms and the one Clifford cross term in −K², combined for this pair, have three terms of coefficient modulus 1/4 for each orientation. By Cauchy–Schwarz their sum is bounded in absolute form by the first contribution to V, since u_x u_z <= (u_x²+u_z²)/2 for u=|psi|. Next

    W_mu W_nu + W_nu W_mu
      = F_mu* W_nu F_mu + (F_mu* [F_mu,W_nu] + its adjoint)/2.

The first term is positive. In the error form [F_mu,W_nu]=(1/2) sum_tau [T_mu,T_nu^tau]; use |F_mu psi(x)|<=u_x+u_(x+e_mu). The same scalar inequality gives the second contribution to V. After using the same-axis identity for B, D*D >= m²+2(m+1)W−M_V as a form. In particular sup defects recover the global 30 epsilon bound. A symmetric scatter can be obtained by averaging this choice of leg with its exchanged counterpart.

Sparse absorption: put U=|psi|. Covariant diamagnetism gives <U,W_free U><=<psi,W psi>, with ordinary periodic scalar W_free and unitarity also on the AP seam. By pointwise Fourier Cauchy–Schwarz,

    |U(x)|² <= G_N [<psi,W psi>+N^(-2)||psi||²],
    G_N = N^(-4) sum_k [N^(-2)+sum_mu(1−cos(2π k_mu/N))]^(-1) <= 3.

For centered representatives, the lattice symbol is at least 8|k|²/N². The sup-norm shell j≥1 has at most 64j³+16j≤80j³ points. Thus G_N≤[1+10 sum_{j=1}^{floor(N/2)}j]/N²≤3 for N≥2. If V≤v0+V_sp and V_sp≥0, then M_V≤η W+κ I with η=3||V_sp||_1 and κ=v0+η/N². At anchor m=−a, 0<a<1, if η≤2(1−a), D(−a)*D(−a)≥a²−κ. For −a<m<0, use D(m)=D(−a)+(a+m)I to obtain sigma_min(D(m))≥sqrt(a²−κ)−(a+m)>0 if κ<−2am−m². Apply this along an explicit link homotopy to infer orientation.

Example: start with an AP-safe flat field, perturb two distinct links of different directions by fixed small noncommuting rotations at operator distance at most 1/200 throughout their shortest-path homotopy. Each link belongs to six plaquettes. Telescoping products gives sum d(P)≤12/200, even if plaquettes overlap, so sum V≤3/10. Taking a=1/2, v0=0 gives η≤9/10, κ≤9/(10N²). At fixed m_N=−b/beta_N this is eventually safe on beta_N~const log N. The flat endpoint has positive charge-normalized Pfaffian by an ordinary mass ray; the fixed-negative-mass section then preserves it. Individual defects need not decrease with N; this is a genuine pointwise enlargement relative to a max O(beta^-1) rule.

The exact fixture uses N=2 4D thermal topology, 192 spin-color coordinates, and two rational small rotations at a common vertex around distinct color axes. It computes all oriented defect traces and scatter weights exactly, then checks nine exact Dirac quadratic forms on local and distributed spinors at three masses. The fixture verifies the implementation, while the analytic proof supplies the uniform-N bound. No claim that typical dense fields are sparse or obey this condition. #53 forest/cycle density comparisons and sampled bad-box estimates concern other controls; they do not imply this form bound or encode its assigned field-wise homotopy.
