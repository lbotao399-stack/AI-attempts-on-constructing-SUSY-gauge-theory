# Actual G_q curvature profile yields native soft count and ambient regulator comparison

Use original normalized massive compensated G_q(a/N), fixed q≥13, even physical AP, β=4logN, true admitted adjoint Wilson H and overlap D. This continues the actual G_q action Chernoff from 14:42, not a product link model.

Set D_i=T_i−I for adjoint unitary parallel shifts (including AP phases), W_i=D_i†D_i/2, S_i=(T_i−T_i†)/2, W=Σ_i W_i, K=Σ_i γ_i S_i. Then X=W−I+K and X†X=(W−I)^2−K²+[W,K]. Terms W_i²−S_i²=2W_i cancel the linear Wilson term. The remaining Wilson cross terms are a positive operator plus plaquette-supported errors: specifically
 D_i†D_iD_j†D_j = (D_jD_i)†(D_jD_i)+D_i†D_j†[D_i,D_j]+D_i†[D_i,D_j†]D_j.
Include its adjoint for the reversed Wilson cross term. Spin terms are −γ_iγ_j[S_i,S_j], and mixed [W,K] also decomposes using shift commutators. Each basic [T_i^±,T_j^±] has a local coefficient transported plaquette minus I times a unitary shift; fundamental chord bound controls adjoint chord by a fixed factor. Thus if B_δ includes every site within fixed distance (say 6) of plaquettes with chord>δ, then for v supported outside B_δ all commutator forms are O(δ)||v||², by finite shifts. Hence <v,X†Xv>≥(1−Cδ)||v||² on a subspace of codimension ≤C|B_δ|. Min–max bounds the dimension of P=√(X†X) eigenspaces below √(1−Cδ) by that codimension.

Intersect native low singular subspace σ(D)≤s with the complement of the stated P-bad eigenspace. Since overlap D is normal, ||D†v||≤s||v|| there. Applying X+P=2DP inside the real quadratic form gives
 <W> =1−<P>+2Re<D†v,Pv> ≤C(s+δ)
on unit vectors. This uses D† on the *v* factor, not an invalid commutation of P and D. For all links, covariant W heat trace is dominated by fixed-color multiple of the scalar periodic trace (random-walk expansion and unitary AP parallel displacements). Hence #W≤w ≤C(1+Vw²) after choosing heat time w^-1; scalar Fourier used only for this diamagnetic upper. Min–max now gives full native count
 #σ(D)≤s ≤ C[|B_δ|+1+V(s+δ)²].
From actual normalized G_q under β, Pr(total Wilson plaquette deficit > A V/β)≤exp[−(A/2−C_q)V]. Taking δ=β^-1/4, |Bδ|≤C A V/√β on this event, and simultaneously all s∈[0,1] satisfy
 #σ(D)≤s ≤ C_A[1+V s²+V/√β].
No structural coercivity per exterior column and no microscopic floor follow. Explicit flat resonant torons already show why an O(1) exact/near-zero population could evade any such estimate.

Ambient partition application: for fixed b≥1, compare masses m=a/N and bm, no changed links or source masks. For a positive singular slot s the original compensated log term is φ_q(x)/4, x=m²(1−s²)/s², with φ_q(x)=Σ_{j=1}^q (−1)^{j+1} binom(q,j) log(1+jx). Its derivative is q! x^(q−1)/Π_{j=1}^q(1+jx), by partial fractions (or the q-th binomial difference of 1/(1+jx)). Thus its logarithmic m derivative is nonnegative and ≤C_q min(1,(m/s)^(2q)); exact zero slots contribute the constant from the explicit physical mass power. Dyadic sum on actual good geometry bounds derivative by C_{q,A}(1+Vm²+V/√β) for m≤mass≤bm (q>1). On the bad event the crude fixed-factor log ratio is at most C_{q,b}V; choose A fixed large so Chernoff beats it. Thus
 0≤log(Z_{G_q(bm)}/Z_{G_q(m)})≤C_{q,b}(1+Vm²+V/√β)=o(V).
The ratio concerns the true global compensated measure and keeps β, AP and all physically relevant fields fixed. This gives a subextensive ambient regulator-variation cost, not a normalized clock lower bound or a solution of exterior localization. No score change.
