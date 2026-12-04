# Exterior staple mismatch as a finite connected-loop expansion

This concerns the actual exterior term left by RG_NATIVE_PIVOT_EQUIPARTITION.md, in the strict near-pole original Wilson–Majorana AP chart. Keep the original positive good law, the complete oriented Pfaffian, original marked normalization, and the separately certified small **absolute signed cofactor** contribution off good. No product-law replacement is made.

## Exact quaternion and loop identities

Let \(U\) be the selected link and \(S_1,\ldots,S_n\in SU(2)\) the oriented Wilson staples transformed so that \(P_i=S_iU^\dagger\) is the incident plaquette based at the same vertex (\(n=6\) on the four-dimensional Wilson lattice). Identify SU(2) with unit real quaternions, \(P_i=(1-a_i,v_i)\), and set \(r=|\sum_i S_i|\),
\[
 A_\ell=\sum_i a_i,\qquad F_\ell=\sum_i v_i,\qquad
 D_\ell=\sum_{i<j}|S_i-S_j|^2=n^2-r^2,
 \quad H_\ell=n-r .
\]
Writing \(s=\Re\sum_i S_iU^\dagger/r\) when \(r>0\), one has
\[
 D_\ell=2\sum_{i<j}\left(1-\tfrac12\Re\operatorname{tr}(S_i S_j^\dagger)\right)
       =2nA_\ell-A_\ell^2-|F_\ell|^2,
 \qquad A_\ell=H_\ell+r(1-s).
\]
The first expression is the sum of native *two-staple Wilson loops*: each pair is the product \(P_iP_j^\dagger\) with its common \(U\) cancelled. This is an original local joint observable, not a product of independent one-face traces. The identity also shows where the exterior term survives: \(r(1-s)=|F_\ell|^2/(r+n-A_\ell)\) when the denominator is positive. This includes the actual identity-side angular chart. The previous radial equipartition diminishes the original mass response to the innovation, not to \(H_\ell\). Moreover \(D_\ell\le2nA_\ell\) follows either from the displayed exact expression or by comparing the variance around the mean staple to that around \(U\).

## Any fixed number of plaquette-pair interactions, with a covariance error

The exact fixed-order expansion
\[
 H_\ell=n\sum_{j=1}^{q}b_j(D_\ell/n^2)^j+\mathcal R_{\ell,q},
 \qquad b_j=\frac{(2j-3)!!}{2^j j!},\quad b_1=1/2
\]
has \(0\le\mathcal R_{\ell,q}\le n(D_\ell/n^2)^{q+1}\) on the *entire* gauge-field space. Indeed \(H_\ell=n(1-\sqrt{1-D_\ell/n^2})\), \(0\le D_\ell/n^2\le1\), all Taylor coefficients are positive and sum to one, including the endpoint. In particular
\[
 H_\ell=\frac{D_\ell}{2n}+\frac{D_\ell^2}{2n(n+r)^2},
\]
where the geometric quartic remainder is bounded by \(D_\ell^2/(2n^3)\) even without a lower bound on \(r\). Higher interaction terms are local products of the exterior loop variable \(D_\ell\) with exact factors and endpoints; no independence or cancellation of different loop pairs is needed.

Under the native one-face moments \(\|a_i\|_{2(q+1),g}\lesssim_q\beta^{-1}\) and actual centered onsite score bound \(\|f_x-\mathbb E_g f_x\|_{2,g}\lesssim\beta^{-1/2}\) of the strict chart, the remainder has \(\|\mathcal R_{\ell,q}\|_{2,g}\lesssim_q\beta^{-q-1}\). Consequently the native centered covariance satisfies the expansion in the original onsite-source covariance units (not a bound relative to the propagated Ward signal)
\[
 \operatorname{Cov}_g(f_x,H_\ell)
  =n\sum_{j=1}^q b_j n^{-2j}\operatorname{Cov}_g(f_x,D_\ell^j)
   +O_q(\beta^{-q-3/2}).
\]
The readout \(H_\ell\) is exterior-measurable, so this is exactly its exterior conditional-mean covariance when that mean is taken on the same signed-to-good chart; a conditional mean cannot be replaced with its gauge-only value. The \(\beta\)-bound is independent of the exterior after integration over the actual chart (it is not a pointwise smallness assertion on atypical exteriors). For a predetermined bounded profile supported on \(M\) links the covariance error is \(O_q(M\beta^{-q-3/2})\), plus the original absolute bad bound summed over the profile. In particular on a four-dimensional ball of radius \(O(\beta^2)\), \(M=O(\beta^8)\), so choosing a fixed \(q\) gives any desired inverse polynomial covariance accuracy for that ball. This does not prove the exterior connected covariance itself decays outside the ball; a volume-summed application needs either native clustering or a separate volume-uniform bound on the true two-staple connected readings.

## Configuration-space obstruction to dropping the leading exterior Wilson term

Set all links except directions 1 and 2 to the identity. On a periodic \(N^4\) lattice use embedded Cartan links \(U_1(x)=\operatorname{diag}(e^{-i\phi x_2},e^{i\phi x_2})\) and \(U_2(x)=I\) except at \(x_2=N-1\), where \(U_2(x)=\operatorname{diag}(e^{i\phi Nx_1},e^{-i\phi Nx_1})\), with \(\phi=2\pi k/N^2\). Every 12 plaquette is the same Cartan element with angle \(\phi\), including the corner by flux quantization. At every directed link in direction 1 or 2 the six plaquette angles in the same rooted convention are \((\phi,-\phi,0,0,0,0)\), so
\[
 F_\ell=0,\qquad r=4+2\cos\phi>0,\qquad
 r(1-s)=0,\qquad H_\ell=A_\ell=2(1-\cos\phi).
\]
This is a deterministic obstruction: even for arbitrarily small curvature and very strong staples, the full Wilson incidence energy can lie entirely in the exterior term while the native radial score's energy is zero. Taking \(k\) closest to \(N^2/(2\pi\sqrt\beta)\) gives \(H_\ell\asymp\beta^{-1}\) and a zero force, for \(\beta=4\log N\); other choices give smaller angles and retain the exact ratio. This is not a statement about their ambient statistical weight, nor is inclusion in any more restrictive all-completion chart assumed. It also explains why a Taylor expansion only in the force cannot supply the missing connected covariance.

The 56,984 exact rational checks use same-convention Cartan staples, interval-boundary stress, and general rational SU(2) quaternions. No score change, native full-volume mixed covariance, or Ward sign is established.
