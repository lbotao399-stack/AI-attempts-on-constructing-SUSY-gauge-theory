# Strong seam Gram resonance does not force any subthermal local alignment

This complements the earlier full top-weighted conditional rank-two obstruction by testing a different implication: even the **exact unique Wilson angular optimum with full-rank Gram and actual Pf/top zero** need not have any subthermal seam plaquette caps. The counterexample is pointwise in the angular conditional law; no uniform probability or ambient lower/upper is inferred. Use the genuine compact adjoint overlap with AP, original positive canonical top \(T_b=c_b^{r/2}\operatorname{Pf}(C[D+tP_b])\), and actual covariant rooted source at fixed terminal resolution.

## The exact algebra: angle selection is not zero residual

At fixed nonangular Wilson history use \(E(R)=\operatorname{Tr}(RK)\), \(K=\sum_e a_e b_e^T\) from the exact compact seam disintegration. A prescribed \(R_*\in SO(3)\) is a stationary point iff \(S=R_*K\) is symmetric (differentiate left rotations). If \(R=\exp(\theta[n]_\times)R_*\), then for symmetric S the exact energy deficit is
\[
 E(R_*)-E(R)=(1-\cos\theta)(\operatorname{Tr}S-n^TSn).
\]
Thus \(R_*\) is a global maximum iff the sum of the two least eigenvalues of S is nonnegative; strict positivity gives uniqueness and local angular coercivity. These are sharp algebraic conditions on **angular selection**, not by themselves necessary for a small Pf/top ratio (a flat toron has K=0 and exact ratio zero), and not necessary for the top-weighted maximizer when Pf/top densities alter pressure.

The actual seam plaquette mismatch at any R is
\[
 \sum_e\big(\|Ra_e-b_e\|^2+(a_{0e}-b_{0e})^2\big)
 =2\sum_e E_{{\rm seam},e}(R).
\]
At the angular maximum, the first sum alone equals
\(\sum|a_e|^2+\sum|b_e|^2-2[s_1(K)+s_2(K)+\operatorname{sgn}(\det K)s_3(K)]\).
The Gram's orientation and curvature do not force this residual or any individual summand small. Magnitude mismatch between each pair survives even exact optimal rotation. A pointwise cap conclusion needs separate control of the residual norm relative to the number of plaquettes and the proposed radius, not merely a concentrated angular Gram.

## Full-rank actual counterexample, all seam plaquettes mismatched

Take conditioned relative wraps \(h_x=I\) and leave the original common angle \(\Omega\) on the temporal seam. Before defining the conditioned spatial frame, choose Cartan spatial fields in every direction
\[
 U_\nu(t,x)=\exp[iu\,f_\nu(x/N)\,v(t/(N-1))\sigma_3],\quad \nu=1,2,3,
\]
with \(v(0)=1,v(1)=-2\), \(v\) smooth and nonconstant, and \(f_\nu\) bounded positive smooth periodic functions independent of \(x_2\). At least one transverse dependence, e.g. \(f_1(x_3/N)\), ensures genuinely nonflat spatial curvature. Take time-independent periodic \(k_x=\exp(i 2\pi x_2\sigma_1/N)\) and set the actual conditioned spatial fields to \(V_\nu(t,x)=k_x U_\nu(t,x) k_{x+\hat\nu}^{-1}\), while keeping the family of wraps \(g_x=\Omega\) in that chosen coordinate frame. This is a legitimate actual uniform-frame conditioned angular family; it is **not** a gauge transformation of the whole Cartan angular ensemble for arbitrary \(\Omega\), since generic \(\Omega\) does not commute with k. The compact conditional gauge choice and actual K are therefore meaningful.

At the seam the vector pairs for directions 1,3 are \((\sin(u f_\nu)n_x,-\sin(2u f_\nu)n_x)\), where \(n_x=R_{k_x}e_3\) rotates uniformly in the \(e_2,e_3\) plane. In direction 2 the exact midpoint quaternion decomposition gives
\[
 a=\cos(u f_2)\sin\Delta\,e_1+\sin(u f_2)n_{\rm mid},\qquad
 b=\cos(2u f_2)\sin\Delta\,e_1-\sin(2u f_2)n_{\rm mid},
\]
with \(\Delta=-2\pi/N\) (periodic branch; trigonometric factors are unambiguous). Indeed if \(k_x=k_{\rm mid}e^{i\Delta\sigma_1/2}\) and \(k_y=k_{\rm mid}e^{-i\Delta\sigma_1/2}\), then \(e^{i\Delta\sigma_1/2}\sigma_3e^{i\Delta\sigma_1/2}=\sigma_3\). The midpoint plane directions sum to zero exactly over \(x_2\); f is independent of \(x_2\), so all cross-terms vanish in the sum. Thus for small positive u and large N
\[
 K=\lambda_+e_1e_1^T-\mathcal M_\perp,\qquad \lambda_+>0,\quad
 \mathcal M_\perp>0\ \text{on the } e_2,e_3\text{ plane}.
\]
The negative plane Gram is the sum of positive \(\sin(u f_\nu)\sin(2u f_\nu)\) times plane rank-one tensors and has both eigenvalues of order \(N^3u^2\), while \(\lambda_+\asymp N\). Hence the unique exact adjoint optimum \(R_*=\operatorname{diag}(1,-1,-1)\) has \(R_*K>0\); its angular curvature is of order \(N^3u^2\). These are exact properties of the **full-rank** seam tensor, not a linearized action or a degenerate rank-one stabilizer.

At either lift \(\Omega_*=\pm i\sigma_1\), all k commute with \(\Omega_*\), so the actual complete field is gauge-equivalent to the original Cartan spatial/time field with that physical temporal wrap. On this field each seam plaquette is conjugate to a Cartan element of angle \(u f_\nu\) (up to sign): the temporal half-turn flips the +u initial Cartan spatial link to -u, while the last slice link is -2u. Therefore **every seam plaquette** is at distance at least \(c u\) from identity. Take \(u\in[c_1/\sqrt\beta,2c_1/\sqrt\beta]\) at physical \(\beta\asymp\log N\); for any \(r_N=o(\beta^{-1/2})\), not one seam plaquette lies in its local identity cap. All actual candidates still lie inside any fixed small admissibility plateau for sufficiently large cutoff since the nontrivial seam plaquettes are O(u) and the interior curvatures O(u/N). There is no synthetic boundary action.

## The genuine retained zero and positive canonical terminal

In the Cartan gauge, the real adjoint color line \(e_3\) is preserved and untouched by every spatial link at every time, even though the rest of the field has magnetic and electric curvature. At the temporal seam the actual half-turn \(\Omega_*=i\sigma_1\) acts on that line as -1; multiplying the physical AP sign gives periodic temporal propagation on the line. Thus the exact native Wilson operator and overlap on this line have the periodic free p=0 zero, with four complex spin labels. In the original gauge the line is covariantly transported \(n_x=R_{k_x}e_3\). The genuine covariant block Q_b reconstructs such a mode coherently on its normalized rooted paths (the AP-compensating temporal sign is included in the section), so the mode survives in the retained range. No pointwise division by raw Pf is used.

Moreover one can choose u in the stated thermal interval with **strictly positive actual T_b** at \(\Omega_*\). At u=0 the complete field is gauge-equivalent to a flat AP half-turn toron; its eight exact charged periodic zero modes are all retained, and \(D+tP_b\) is invertible (positive shift on the zero subspace, accretive overlap circle on the complement). As u varies in a fixed small real interval containing zero the native Wilson sign kernel remains uniformly gapped by finite-range norm comparison to that flat toron, and Q_b travels along the actual rooted paths. The finite canonical Pfaffian is real analytic in u, nonzero at zero, hence its zeros cannot fill any interval. Pick u in the thermal interval avoiding its discrete zeros at each cutoff. The orientation is the original positive one. At the resulting exact Wilson maximum
\[
 T_b>0,\qquad \operatorname{Pf}(CD)/T_b=0,
\]
and all seam plaquettes remain separated from every proposed subthermal local cap. This suffices to refute an implication from the strongest angular Gram conditions plus local **physical normalized** Pf/top smallness to such alignment. At fixed finite cutoff continuity supplies open neighborhoods with small ratio, positive top and persistent mismatch, but with no uniform probability claim. In particular it does not estimate top-weighted mass near the maximizing coset as cutoff varies, and does not refute the ambient terminal bound. No score change.
