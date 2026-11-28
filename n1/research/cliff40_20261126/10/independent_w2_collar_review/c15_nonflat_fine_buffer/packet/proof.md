# One Polyakov buffer supplies a bare-Wilson gap, not the blocked C15 gap

Source anchor: #160 509950d1363b815b4796863d99e5a4b00a7598c9, c15_native_holonomy/packet/proof.md. Work in its finite four-dimensional periodic gauge torus with AP temporal fermion seam, fine side N=L n_c, Wilson r=1, and the same adjoint norm. The normalized hopping shifts are unitary. Euclidean gamma matrices are Hermitian unitary and anticommute for distinct directions. All bounds below use the operator norm.

Let epsilon bound sup_p ||Ad U_p−I|| for elementary plaquettes. AP seam signs cancel around any elementary plaquette, also at the seam. Thus every oriented [T_mu^s,T_nu^t], mu != nu, s,t=±1, has norm ≤epsilon, by multiplying by the inverse shifts and identifying the conjugate oriented plaquette. Let
  A_mu=I−(T_mu+T_mu*)/2,  B_mu=(T_mu−T_mu*)/2,
  W=sum A_mu, K=sum gamma_mu B_mu,  D(0)=W+K.
Then A_mu ≥0, B_mu*=-B_mu, W*=W, K*=-K. Same-axis A_mu and B_mu commute. Each cross-axis [B_mu,B_nu] or [A_mu,B_nu] has norm ≤epsilon by the four-term expansion, each coefficient magnitude 1/4. The spin matrices commute with shifts. Therefore
  D(0)*D(0)=W^2−K^2+[W,K]
    >= W^2+sum(-B_mu^2)−18 epsilon I,
since −K² = sum(-B_mu²)−sum_{mu<nu}gamma_mu gamma_nu[B_mu,B_nu], error ≤6epsilon, while [W,K] error ≤12epsilon. The individual errors are Hermitian in these formulas. The same inequality holds on any torus volume; it does not sum over sites.

The temporal shift around N links satisfies T_0^N = −Ad H(x), in a convention where the opposite shift uses the inverse; all eigenangle distances to 1 are unchanged by inversion. Suppose at one spatial basepoint x0, sigma_min(I+Ad H(x0)) >= beta>0. A neighboring temporal winding, transported back by the connector, differs by an ordered conjugated ribbon of N plaquettes; unitary telescoping bounds its difference by N epsilon. A spatial route to x of length d(x,x0) therefore gives ||Ad H(x)−U Ad H(x0) U*|| ≤ N d(x,x0)epsilon, after fixing both winding basepoints at the same time slice. Transport along time conjugates winding loops exactly. On the cubic spatial torus use shortest spatial coordinate routes of length <=D_perp=3 floor(N/2). By singular value Lipschitz,
  sigma_min(I+Ad H(x)) >= rho=beta−N D_perp epsilon.
Require rho>0; if the buffer is available uniformly then use that value as rho with no subtraction. Let b=2 arcsin(rho/2). Since all eigenvalues of T_0 raised to the Nth power have principal angle |arg|≥b, each temporal eigenvalue itself has |arg|≥b/N, hence A_0 >= mu I for mu=1−cos(b/N).

For unit psi let d=||D(0)psi||. Because Re<psi,D(0)psi>=<W> >=<A_0>, the spectral subspace A_0>1 has weight ≤d. On A_0<=1, -B_0^2=A_0(2−A_0)>=mu I, and on its complement −B_0²≥0. Thus for every psi,
  d² >= mu(1−d)−18epsilon.
When 18epsilon<mu this implies
  d >= (sqrt(mu²+4(mu−18epsilon))−mu)/2.
A simpler sufficient margin is 18epsilon<=mu/4; then d²>=mu/4 for d<=1/2, and d>=sqrt(mu)/2 is immediate for d>1/2 since mu<=1 at N>=2. Finally D(m)=D(0)+mI, so sigma_min(D(m))>=sqrt(mu)/2−|m| by the triangle inequality; this explicitly handles negative native masses O(L^-5). For fixed n_c and a fixed surviving buffer, this gives ||D(m)^-1||=O(N)=O(L); the constant grows at least proportionally to n_c in this estimate, so no uniform-in-n_c claim. Plaquette smallness needs epsilon=O(N^-2) with explicit positive margin. No matrices, data or numerical fit are needed.

A *trivial-flat common coefficient chart* does not follow from those gauge invariants. On a flat torus with temporal links I and a noncentral constant spatial toron h, epsilon=0 and the temporal buffer is maximal (beta=2), but there is a nontrivial spatial winding. In every periodic adjoint gauge transform that preserves the original AP seam, unitary multiplication around the winding gives N max_e ||Ad U_e−I|| >= ||Ad(h^N)−I|| >0. Thus epsilon, temporally computed alone, does not control the same-chart coefficient defect against the trivial flat anchor. In particular a seam gauge transform may only trade a uniform connection for a twisted transition, not eliminate the physical winding while keeping the native convention. This is a necessary-condition obstruction, not a disproof that such a background might happen to satisfy a large threshold or that a separate toron-adapted anchor could work.

Remaining native C15 assumption: a separately proved uniform blocked lower singular value for C=(I+QD^-1Q*)/L, or equivalently a uniform upper norm for the physical Schur complement, on the same represented configuration set. Bare Wilson resolvent upper bounds alone cannot provide it (even an abstract Q=0 obeys the available contraction estimates, but gives C=I/L). Also no Pfaffian orientation/path, law or tail/source-derivative bound is claimed. The present lemma is a strict analytic half-bridge and the original zero-curvature obstruction survives if the AP Polyakov buffer vanishes.
