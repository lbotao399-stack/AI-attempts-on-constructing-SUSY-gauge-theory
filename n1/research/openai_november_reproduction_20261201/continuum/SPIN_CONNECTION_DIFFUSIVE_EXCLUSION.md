# Native diffusive exclusion with a deterministic unitary spin connection

Keep the original physical Wilson–Majorana AP state and mass domain used in NATIVE_AP_EXCLUDES_DIFFUSIVE_ADJOINT_WINDOW.md. The connection below is a probe on the original spatial gauge fields, not a new transfer or fermion measure. Choose deterministic \(U(d)\) matrices \(S_e\) on oriented spatial links, with opposite orientation \(S_{-e}=S_e^*\) and fixed spin dimension \(d\). They may vary arbitrarily with position and lattice size, but not with the gauge-field pivot variables. Let \(L_{U,S}=D_{U,S}^*D_{U,S}\) for the unitary connection \(\operatorname{Ad}(U_e)\otimes S_e\). The local heat diagonal remains dominated in norm by the scalar graph heat kernel (the heat expansion uses only unitary transports).

## Uniform holonomy failure bound

Use the same two plaquettes with private pivots and frozen exterior. Their color holonomies are independent Haar in pivot volume, and each spin holonomy \(B_j\in U(d)\) is fixed. The product holonomy is \(\operatorname{Ad}(H_j)\otimes B_j\). Write \(n_j\) for its color axis and \(\theta_j\in[0,\pi]\) for the fundamental SU(2) angle. In the complexification of the color representation the two charged eigenphases are \(\pm2\theta_j\); the neutral color line is \(\mathbb C n_j\). For each eigenphase of \(B_j\), the condition that a charged product eigenvalue has distance less than \(\varepsilon\) from 1 restricts \(\theta_j\) to intervals of total length \(O(\varepsilon)\), uniformly in that eigenphase. The Haar angle density \(2\sin^2\theta_j/\pi\) is bounded and is independent of the uniform color axis. Consequently outside a volume \(O_d(\varepsilon)\) among the two pivots, each holonomy contributes a positive squared defect at least \(\varepsilon^2 (I-n_jn_j^*)\otimes I_d\). Hence the combined tag has threshold at least \(\varepsilon^2(1-|n_1\cdot n_2|)\). Its failure volume is bounded by
\[
 C_d(\varepsilon+\tau/\varepsilon^2)\le C'_d\tau^{1/3}
 \qquad (\varepsilon=\tau^{1/3}).
\]
The axis bound follows from the two nonzero eigenvalues \(1\pm|n_1\cdot n_2|\) of \(n_1n_1^*+n_2n_2^*\). The matrices \(B_1,B_2\) need not commute. When the spin holonomies are both trivial the sharper color-only \(O(\tau)\) estimate applies directly.

## Native probability

The same six-dimensional fractional Sobolev form bound and true native fractional electric moment imply
\(\omega(\mathcal B_{S}(\tau))\le C_d(1+\beta)\tau^{1/18}+O(N^{-1})\)
for the fraction of bad spin tags. The two-loop telescope is unchanged for unitary transport. Uniform scalar heat domination gives \(\sup_x\|f(x)\|^2\le C(1+A^{3/2})/V\) for a normalized spinorial eigenmode of covariant energy at most \(A/N^2\), including a Neumann box of fixed volume fraction after adjusting constants. Good tags thus force energy at least \(c\tau\) whenever the bad fraction is at most \([2C(1+A^{3/2})]^{-1}\). Choosing \(\tau=N^{-7/4}\) and \(A=N^{1/20}\), the standard contradiction and Markov bound give
\[
 \omega\!\left({\bf1}_{\{\lambda_{\min}(L_{U,S})\le N^{1/20}/N^2\}}\right)
 \le C_d(1+\log N)N^{-1/45},\qquad \beta=4\log N.
\]
The test works in the original thermal state; it does not require any signed-Pfaffian absolute-value comparison. It excludes a fixed-window spin-unitary kinetic dressing of this type, not the actual transfer odd gap.

## Actual spatial Wilson first-order operator: narrower consequence

With standard Euclidean Hermitian spatial gamma matrices commuting with adjoint links, the usual spatial Wilson operator in lattice units is
\(D_W(m)=mI+(r/2)L_U+\frac12\sum_i\gamma_i(T_i-T_i^*)\), with the scalar color Laplacian tensored by spin and positive \(r\). Its last term is anti-Hermitian, so \(\|D_W(m)f\|\ge m+(r/2)\lambda_{\min}(L_U)\) for normalized \(f\) whenever the right side is positive. This gives a native massless spatial singular-value exclusion and the same bound in a shrinking near-zero negative mass cap, but not at a negative bare mass of order \(1/\log N\). In that latter window a singular-vector test \(\|D_W(m)f\|\le\epsilon\) only yields \(|\langle f,L_Uf\rangle+2m/r|\le2\epsilon/r\). The first-order Wilson hopping uses chiral projectors, not a unitary edge connection, so an exclusion for arbitrary spin-unitary dressing cannot substitute for an estimate of this interacting operator or of the physical time-transfer odd spectrum.
