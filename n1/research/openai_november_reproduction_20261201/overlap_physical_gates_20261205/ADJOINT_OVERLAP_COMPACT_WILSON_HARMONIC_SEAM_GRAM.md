# Exact compact Wilson harmonic conditional and seam character Gram

This is an angular disintegration of the **actual compact Wilson link measure**, with no spatial stationarity assumed. It separates the known positive Wilson factor from the still actual Pfaffian/source and any explicit admissibility collar, and shows when full SU(2) Haar translation really holds. It does not assert a marginal uniform holonomy after averaging the remaining variables.

## Exact compact change of variables

Use maximal temporal tree gauge on each spatial column, leaving only the original temporal wraps \(g_x\in SU(2)\). Original normalized link Haar becomes normalized Haar on all unfixed spatial links and independent normalized Haar \(dg_x\): order the tree elimination and multiply each remaining variable on left/right by fixed tree variables, which preserves normalized Haar. If desired further choose a spatial rooted spanning tree on the last slice to fix the common comparison frame; temporal tree gauge remains intact because this gauge transformation is static in time. This further change is again a product Haar tree substitution, not a Faddeev--Popov approximation. The remaining common global color rotation changes all adjoint frame matrices by conjugacy and does not alter the criteria below. The common angular variable is defined relative to this selected rooted frame; it is not a gauge-independent assignment of a common uncompensated link rotation at every site.

At a fixed spatial root x*, set \(\Omega=g_{x_*}\) and \(g_x=\Omega h_x\), \(h_{x_*}=I\). Bi-invariance of Haar gives *exactly* \(d\Omega\prod_{x\ne x_*}dh_x\). Condition on the spatial link history and the h variables. Each temporal wrap plaquette is, in a fixed orientation,
\[
 g_x V_i(0,x)g_{x+\hat i}^{-1}V_i(N-1,x)^{-1}
 =\Omega A_e\Omega^{-1}B_e^{-1},\quad
 A_e=h_xV_i(0,x)h_{x+\hat i}^{-1},\quad B_e=V_i(N-1,x).
\]
Every other fine plaquette is independent of \(\Omega\). Write unit quaternions \(A_e=(a_{0e},a_e)\), \(B_e=(b_{0e},b_e)\); the latter vector entries are in the common real rooted adjoint frame. If \(R_\Omega\in SO(3)\) denotes adjoint rotation, the exact angular Wilson energy contribution uses
\[
 \tfrac12\operatorname{Tr}(\Omega A_e\Omega^{-1}B_e^{-1})
 =a_{0e}b_{0e}+b_e^T R_\Omega a_e.
\]
Hence the conditional Wilson angular factor is \(e^{\beta\operatorname{Tr}(R_\Omega K)}\,dH(\Omega)\) up to normalization, with the actual seam cross-Gram
\[
 K=\sum_{e\text{ at seam}} a_e b_e^T.
\]
This is an adjoint-character matrix coefficient, not an ansatz projecting a generic action to a single class angle. Remaining Pfaffian, exact canonical top, source minors, and any collar factors multiply this density as their actual functions on this same angular history.

## Exact Haar and translation criterion

Orthogonality of \(SO(3)\) matrix coefficients gives mean zero and \(\int [\operatorname{Tr}(RK)]^2dR=\|K\|_F^2/3\). Thus conditional Wilson Haar is full Haar iff \(K=0\). A right translation \(\Omega\mapsto\Omega w\) is measure-preserving for the conditional Wilson density iff \(R_w K=K\); equivalently \(R_w\) fixes every vector in the actual column range of K. This follows by putting \(M=(R_w-I)K\) and using the same orthogonality, not by assuming that the Wilson integrand can be conjugated away. A left translation similarly requires \(K R_w=K\). In particular a rank-one Gram retains just its rotation stabilizer, whereas generic rank at least two leaves only the SU(2) center as exact right translations.

For exact sharp quantitative comparability, singular values \(s_1\ge s_2\ge s_3\) of K give
\[
 \operatorname{osc}_{R\in SO(3)}\operatorname{Tr}(RK)=2(s_1+s_2).
\]
Indeed determinant-constrained orthogonal Procrustes yields max \(s_1+s_2+\operatorname{sgn}(\det K)s_3\), min \(-s_1-s_2+\operatorname{sgn}(\det K)s_3\), by diagonalizing K via SVD and assigning the determinant sign to its least singular direction. The rank-deficient case follows by continuity. Thus cutoff-uniform bidirectional Wilson comparison with full Haar is equivalent to a uniform bound on \(2\beta(s_1+s_2)\). For one right translation the exact log-density difference has supremum of its absolute value \(\beta\|(R_w-I)K\|_*\), using the same max/min formula. This is the correct angular action cost for any proposed harmonic translation.

If the model includes a local plaquette collar multiplying Wilson weight, the exact conditional formula includes its full product \(\prod_e w_\beta(\Omega A_e\Omega^{-1}B_e^{-1})\). A sufficient truly same-history near-Haar criterion is bounded \(2\beta(s_1+s_2)\) **and** a uniformly bounded angular oscillation of the log of this product with no angular zeros. For example this latter condition is immediate when every possible seam plaquette lies in the unit plateau of the chosen collar. A sufficient exact translation criterion is that the Wilson condition holds and the collar product is invariant (in particular, each affected trace is invariant when \(R_w a_e=a_e\) for every e). The physical Majorana/Pf or canonical top factor is not set equal to one: the derived condition compares only the common angular base, so can transfer a separately proved uniform Pf/top comparison on that same family, not create one.

## Near-seam alignment may force concentration, even on excellent local cells

At the actual orientation \(\Omega_0\), write \(a'_e=R_{\Omega_0}a_e\). If the original temporal seam plaquettes are nearly identity, \(a'_e\approx b_e\). Then the effective Gram is close to the **positive** magnetic/frame Gram \(G=\sum_e b_e b_e^T\):
\[
 \left\|\sum_e a'_e b_e^T-G\right\|_*\le
 (\sum_e|a'_e-b_e|^2)^{1/2}(\sum_e|b_e|^2)^{1/2}.
\]
The first factor is bounded by the actual seam Wilson deficit square root, because \(|q_{\Omega_0 A_e\Omega_0^{-1}}-q_{B_e}|^2=2E_{{\rm seam},e}\). If alignment is exact, the angular cost relative to \(\Omega_0\) is the positive quadratic form \(\frac12\sum_e|Rb_e-b_e|^2\). So small seam curvature alone tends toward an alignment weight, not free harmonic averaging, unless the full frame Gram itself is sufficiently small or appropriate cancellations are independently verified.

For a concrete genuine nonflat compact family, take the static commuting spatial links
\(V_1(x)=\exp(i a f(x_2/N)\sigma_3/N)\), \(V_2=V_3=I\), with smooth positive nonconstant f and small fixed \(a>0\) such that \(af\) stays uniformly away from central angles. Take \(h_x=I\) in an Abelian rooted frame, hence \(A_e=B_e\). At \(\Omega=I\) every seam temporal plaquette is identity while actual spatial curvature is nonzero of order \(N^{-2}\). Every color vector is parallel to \(e_3\); \(K=\lambda e_3e_3^T\), \(\lambda=\sum|b_e|^2\). Even after a compatible Cartan spatial tree gauge, \(\lambda\ge cN\): on each of the \(N^2\) disjoint x1 winding cycles its holonomy is uniformly separated from the center. Choose nearest center signs link by link, telescope the product against their central product, and use Cauchy--Schwarz to conclude \(\sum_{\text{cycle}}|b_e|^2\ge c/N\). This coercivity is not a consequence of a pathological gauge frame. In an axial rooted tree with depth O(N), all angles can also be kept O(a), so by taking a small the entire possible seam family may lie in a standard fixed small admissible plateau.

The actual conditional Wilson angular law now has \(u=(R_\Omega)_{33}\) density proportional to \(e^{\beta\lambda u}\) on [-1,1], because Haar rotates a fixed axis to a uniform point on S². For fixed \(\delta>0\), its mass at \(u\le1-\delta\) is \(O(e^{-\beta\lambda\delta})\). At \(\beta\asymp\log N\) full SU(2) Haar fails strongly; Haar translations inside its commuting U(1) remain exact at this reference, but a transverse noncommuting commutator word does not preserve this Wilson weight in general. This is a conditional statement stable by continuity on open neighborhoods at each finite cutoff; it does not assign uniform probabilities to such neighborhoods under actual compact law. It shows explicitly why the flat complete-Haar cancellation cannot be carried over only by local seam smallness. No ambient spectral result or score.
