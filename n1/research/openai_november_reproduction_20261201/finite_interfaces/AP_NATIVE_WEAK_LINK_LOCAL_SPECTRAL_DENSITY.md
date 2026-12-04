# Deterministic local low-band density for weakly nonflat native Wilson links

Work on the static spatial \(N^3\) torus with original Wilson–Majorana Nambu convention, \(|m|\le1/2\), allowing a mass of either sign \(m=\mu/N\). Take periodic spatial shifts for the free reference and keep the original temporal AP convention. At every link impose only
\[
 \eta=\max_{e\ \mathrm{spatial}}\|\operatorname{Ad}(U_e)-I\|.
\]
There is no spatial homogeneity, commutation, plaquette assumption, or random-gauge average. Let
\(S_U=L_U^\dagger\operatorname{diag}(b_U,(b_U^{-1})^T)L_U\),
\(L_U=\left(\begin{smallmatrix}I&0\\P_U&I\end{smallmatrix}\right)\),
and \(B_U=S_U-I\), with the native \(b_U=4+m-\frac12\sum_i(T_i+T_i^\dagger)\) and \(P_U\) from the static Wilson transfer. For each unit-vector Nambu site pin \(e_{x,a}\),
\[
 \langle e_{x,a},{\bf1}_{[-u,u]}(B_U)e_{x,a}\rangle
 \le C(u+\eta+N^{-1})^3,\qquad 0\le u\le1. \tag{1}
\]
All constants are uniform in the actual static field, \(m,N,x,a\). In particular at \(\eta\le C_0/N\) this gives the per-site exponent 3 used by AP_NATIVE_SELECTED_WICK_LOCAL_DENSITY, with no global spectral-gap assumption and no restriction to commuting torons.

## Mixed-norm perturbation for the genuine native matrix

Use block Euclidean norms on each site, with the spatial \(\ell^1\) sum or \(\ell^2\) norm. Covariant shifts and their adjoints have induced norm one in both norms, since each is a site permutation times orthogonal adjoint color rotation (and the fixed spin matrices have unit norms). Perturbing the shifts off identity costs at most \(\eta\) in both norms, hence \(b_U-b_0,P_U-P_0\), and the adjoint of the latter cost \(C\eta\). The inverses \(b_U^{-1}\) have both norms bounded by \(2\): expand \((4+m-J_U)^{-1}\) in the convergent Neumann series \(\|J_U\|\le3,\ 4+m\ge3.5\). Transposes in the Nambu block obey the same bound and perturbation estimate, either by transposing the Neumann series or by using the transposed shifts, which are again isometric. The inverse difference formula, followed by telescoping the three true Nambu factors, proves
\[
 \|V\|_{1\to1}+\|V\|_{2\to2}\le C_1\eta,\qquad V=B_U-B_0.
\]
It is important that \(V\) is the full Nambu perturbation, including the inverse, not a nearest-neighbor replacement for \(S\).

## Free resolvent has two complementary spatial norms

Set \(R_0=(B_0-ir)^{-1}\), \(N^{-1}\le r\le1\). The free symbol is smooth with uniformly bounded derivatives of the matrix and its inverse building block \(b_0(k)^{-1}\) on the Brillouin torus. Its Nambu eigenvalues are \(e^{\pm E(k)}\) with
\[
 \cosh E(k)-1=\frac{(m+w(k))^2+\sum_i\sin^2 k_i}{2(1+m+w(k))},\qquad
 w(k)=\sum_i(1-\cos k_i).
\]
Consequently \(\min|\operatorname{spec} B_0(k)|\ge c|k|\) on the centered cube, uniformly for \(|m|\le1/2\). Near zero use the sine-square term; away from zero use compactness and absence of zeros (a nonzero corner has \(w\ge2\)). Convert \(E\) to \(e^{\pm E}-1\) on its compact range. Thus the free complex resolvent matrix symbol has norm \(\le C/(r+|k|)\). Its derivatives up to order 2 have norm \(\le C_j(r+|k|)^{-1-j}\), by differentiating the full matrix inverse rather than individual eigenvectors, even at crossings.

To obtain the induced \(\ell^1\to\ell^1\) bound, split the continuous matrix symbol by a smooth dyadic partition into an inner ball at scale \(r\), annuli of scales \(s=2^j r\le c_0\), and a smooth outer piece at scale \(1\). On a piece \(F_s\), derivatives of order \(j\le2\) have \(L^2\) norm \(O(s^{3/2-1-j})\). Weighted coefficient Cauchy–Schwarz with \(\sum_{n\in\mathbb Z^3}(1+s^2|n|^2)^{-2}=O(s^{-3})\), then weighted Plancherel, gives
\[
 \sum_n\|\widehat F_s(n)\|\le
 C s^{-3/2}\sum_{j\le2}s^j\|D^jF_s\|_2 \le C/s.
\]
Sum the geometric series; periodizing the absolutely summable coefficient kernel onto the finite torus cannot increase its \(\ell^1\) norm. For the square resolvent instead use the finite torus grid: Plancherel and shell counts give
\[
 \|R_0\|_{1\to1}\le C/r,\qquad
 \|R_0^2\|_{1\to2}\le C r^{-1/2}.
\]
Indeed the squared column norm is bounded by \(C N^{-3}\sum_k(r+|k|)^{-4}\le C/r\). Here \(r\ge1/N\) ensures the \(O((Ns)^3)\) count on every dyadic shell \(s\ge r\), including the origin. The operator norm bound \(\|R_0\|_{2\to2}\le1/r\) follows from self-adjointness.

## Low-band comparison on a single site

If \(r\ge K\eta+N^{-1}\) for a sufficiently large field-independent \(K\), the two inverse factors in the **ordered** identity
\[
 R_U^2=(I+R_0V)^{-1}R_0^2(I+V R_0)^{-1},\qquad R_U=(B_U-ir)^{-1},
\]
have norms at most 2 in \(\ell^2\to\ell^2\) on the left and \(\ell^1\to\ell^1\) on the right. This obtains \(\|R_U^2e_{x,a}\|_2^2\le C/r\); using only the Hilbert-space operator norm on the right would lose the claimed local exponent. Spectral calculus gives
\[
 {\bf1}_{[-r,r]}(\lambda)\le \frac{4r^4}{(\lambda^2+r^2)^2}.
\]
Combine with the column bound for local spectral mass \(\le C r^3\), and choose \(r=\max(u,K\eta+N^{-1})\) when that is at most 1. Otherwise the total local mass one is sufficient after increasing \(C\). This also covers exact kernel eigenvectors without selecting a zero-mode convention.

At \(\eta=O(1/N)\) the earlier three-cutoff sparse-pencil proof now yields selected onsite/projector entry error \(O((\epsilon+N^{-1})^3)\) and range \(O(\epsilon^{-1}\log(N/\epsilon))\), including genuinely inhomogeneous noncommuting links. For larger perturbations the same split gives \(O((\epsilon+\eta+N^{-1})^3)\) by summing the fifth-power dyadic tails. These results hold for static prescribed neighborhoods of the trivial adjoint reference; they do not assert such link control under the full interacting measure, control a rescaled marked AP pair at criticality, or close a scoring gate.

The exact replay uses periodic grid shell counts, genuine distinct-axis rational adjoint rotations, and noncommuting rational complex matrix tests of the ordered resolvent identity. Fourier estimates and the spectral application are analytic; a finite checker is not a gauge integration.
