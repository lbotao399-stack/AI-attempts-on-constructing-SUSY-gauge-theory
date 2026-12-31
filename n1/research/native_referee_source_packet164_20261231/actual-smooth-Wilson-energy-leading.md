# Actual original smooth continuum sampling: leading total Wilson energy contraction, December 31

Restricted deterministic source, fixed smooth periodic SU(2) connection A on fixed four-torus, all derivatives bounded (use C∞), fine h and coarse H=Lh, fixed actual odd L,J. Literal links are actual continuum parallel transports on fine coordinate bonds. Original good patches are admitted for h small by local radial gauge; actual unique minimizing predictor Q has exact source coefficient from B1 (independent link-jet proof): root-relative log(Q_b P_b(A)^−1)=(Lσ²/2)h³ J_μ(x)+O(h⁴), where P_b(A) is true straight H-link holonomy based at x, σ²=J(L²−1)/12, J_μ=Σν D_ν F_{νμ}. This is not the full quantum physical gauge class; original weak action lower tail makes uniformly smooth bare configurations rare. We prove total action expansion and global contraction to leading order, not arbitrary all-order nonlinear nonexpansion.

## 1. Continuum Bianchi cancellation identity

With F_ij antisymmetric, D=∂+[A,·], define K_ij=Σ_k [F_ik,F_kj]. Bianchi D_kF_ij+D_iF_jk+D_jF_ki=0. Apply D_k and sum, commute [D_k,D_i]F_jk=[F_ki,F_jk], yielding
 Σ_k D_k² F_ij=D_i J_j−D_j J_i−2 K_ij.
Pair with F_ij, sum i<j, integrate periodic invariant inner product. The left is −||DF||²; curl J pairing is −||J||², hence
 2 ∫Σ_{i<j}<F_ij,K_ij>=||DF||²−||J||².
Thus local affine single-orientation cubic excess need not obstruct global energy: covariant derivative terms have exactly the required structure. We do not infer lattice identity merely from this continuum one.

## 2. Exact continuum holonomy expansion for the original Wilson chord action

For each ij face of side h, choose local radial gauge centered at its midpoint x (need not choose common global gauges). Radial gauge formula A_μ(y)=∫_0^1 t y^ν F_{νμ}(ty) dt (F in actual transported root gauge) gives A on the ij plane leading ½ y^ν F_νμ(x). Along face all leading link logarithms are multiples of SAME F_ij, so every leading commutator in ordered holonomy is zero. Derivative corrections in individual link logs O(h³) imply Magnus/BCH second commutator first nonzero O(h⁵). Thus to order h⁴ loop log is ordinary line integral ∮A. Ordinary Stokes ∫(∂iA_j−∂jA_i)=∫(F_ij−[A_i,A_j]); bracket leading parallel term zero, remainder O(h³) pointwise and O(h⁵) integrated. At midpoint radial gauge A(x)=0, symmetric derivatives ∂_(i A_j)=0, so second symmetric derivatives of F equal D_(iD_j)F. Centered square integral cancels odd terms and has mean y_i²=y_j²=h²/12. Therefore uniformly in x
 log U_ij = h² F_ij(x)+(h⁴/24)(D_i²+D_j²)F_ij(x)+O(h⁵).
Root conjugation does not affect chord. Original r(exp X)²=||X||²+O(||X||⁴), so
 r(U_ij)²=h⁴||F_ij||²+(h⁶/12)<F_ij,(D_i²+D_j²)F_ij>+O(h⁷).
Original Wilson E_h(A)=Σ_{faces} s(U_p)=½Σ r². Smooth periodic midpoint lattice quadrature (Fourier decay, all orders) gives
 E_h(A)=½∫Σ_{i<j}||F_ij||²−(h²/24)Γ_F+O(h³),
 Γ_F=∫Σ_{i<j}(||D_i F_ij||²+||D_jF_ij||²).
Same holds H in place of h, and smooth uniformly bounded connection families. No omitted mixed-orientation cubic at this order: local ordered holonomy bracket leading same F_ij vanishes, covariance enters actual D².

## 3. Combine actual minimizing predictor with a nearby smooth connection

Let c=σ²/2. B1's literal actual analytic local link expansion gives Q relative P_H(A) leading H h² c J at starting root. Its order-h⁴ coefficient is smooth in physical root x: finite stencil, smooth input holonomy jets, actual minimizing analytic germ; fixed global gauge can be used only to name smooth coefficients (local radial gauge used for computation). For Ã_h=A+c h² J, exact straight H-link transport varies at leading H c h² J, matching Q to order h³. The residual order-h⁴ link coefficient is a smooth su(2)-valued one-form coefficient in this fixed global gauge. Add h³ K_μ(x) to Ã_h with K chosen as that residual coefficient divided by L; leading change of link transport is H h³ K=L h⁴ K. This matches Q_b to O(h⁵) uniformly. Denote the resulting actual smooth comparison connection A_h=A+c h² J+h³K. Its exact adjoint transformation property is not needed for numerical action comparison, and all fields have uniformly bounded derivatives. Reversed actual predictor and comparison links use inverses, so each coarse plaquette differs by O(h⁵) by ordered product telescoping. Both actual coarse plaquette chords O(h²); difference of their r² is O(h⁷), hence on fixed torus E_H(Q)=E_H(A_h)+O(h³).

Continuum action variation:
 F(A_h)=F+c h²(d_A J)+O(h³),
 ½||F(A_h)||²−½||F||² = c h²∫Σ_{i<j}<F_ij,D_iJ_j−D_jJ_i>+O(h³)
 =−c h²||J||²+O(h³).
Γ_{F(A_h)}=Γ_F+O(h²), so H² times its change is O(h⁴). Applying §2 to both H and h yields the actual original total predictor energy comparison
 E_H(Q)−E_h(A)
 = −h²[ (σ²/2)||J||² + ((L²−1)/24) Γ_F ]+O(h³).
The smoothing part behaves as forward covariant Yang-Mills gradient flow to leading order, the straight coarsening part adds nonpositive directional derivative penalty. This is compatible with B1 actual affine O(ε³) local orientation excess: cross-root derivative terms and global summation are essential.

## 4. Scope

Fixed smooth continuum connection sampled exactly, fixed L,J, small h, noiseless actual minimizing predictor. No arbitrary weak rough field, no uniform bound in high derivatives, no actual quantum finite-rank likelihood or hard packet control. Original actual Gevrey fine-action lower-tail shows globally uniformly bounded physical potential/curvature class is super-rare; this is a geometric consistency and candidate structural guide only. A generic all-history energy theorem would need a discrete covariant analogue controlling the same remainder by actual weighted curvature derivatives and original owner/noise laws, not smooth approximation of arbitrary physical histories. Parent and B1 notified.