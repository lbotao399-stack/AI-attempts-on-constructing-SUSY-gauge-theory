# Eliminate the relative source angle while retaining the true coupled spectators

Keep the original native heavy N=36 geometry of WARD_NATIVE_COUPLED_PAIR_MARKED_ORIENTATION, including complete sources, AP histories, the shared Wilson plaquette for the two spectators, and the full cofactor responses. Both source scalar components are initially \(b=399/401\). Write their vector parts as \(u,v\) of fixed length \(a=40/401\), and \(t=u\cdot v/a^2\). The Wilson weight of each marked link depends only on its scalar component: each of its six staples is the identity in this particular exterior and neither marked link shares a plaquette with an active spectator or the other mark. Hence when integrating both axes under their conditional Wilson law, \(t\) has the uniform probability law on \([-1,1]\). This is a reduction of the raw moments, not a change of the defining absolute reference.

## Why a three-point rule is exact, rather than a numerical angular quadrature

At each directed bond column group the rank-one Wilson spin matrix factors out. The color factor is \(R(u,b)^{\pm 1}-I\); its entries have quaternion degree two and its adjugate has entries \(4u_i u_j\). Its determinant is zero. Thus any nonvanishing minor in one such column group consumes at most degree two, as the second minors are adjugate entries. A link appears in two directed groups, giving degree at most four in that link for a pure unfolded or bordered cofactor. The same argument controls the reader's bottom row because it comes from the same grouped color factor. The single original clover at that mark has explicit factor \(bu\); the other mark contributes its own factor \(bv\). The extra degree in one mark is therefore at most one in its direction at fixed radius. The six separated raw rows have degree at most five in each angular vector, the vacuum at most four. This factorization includes the correction of the propagator inside the bordered determinant and can be checked directly in the native orientation reconstruction.

After integration of the spectator pair, the simultaneous SO(3) rotation of both marks changes none of the raw scalar entries (rotate both spectator fields as well; their Wilson coupling uses their dot product). Fix the other axis and average the polynomial over its stabilizer SO(2). Every surviving perpendicular monomial becomes a power of \(1-t^2\), times a power of \(t\), so each resulting row is a polynomial in \(t\) of degree at most five. The normalized Haar mean is exactly
\[
 I_{\rm ang}={5I(-\sqrt{3/5})+8I(0)+5I(+\sqrt{3/5})\over18}.
\]
This follows by matching the even moments \(1,1/3,1/5\), all other degrees through five being odd. Form \(P\) and \(\widehat\delta\) **after** combining these independent conditional first moments.

## Verified native angular Haar result at the fixed source radii

The two off-center cases each replayed 1,228 native 24-dimensional cofactor solves; the perpendicular case has both 48- and 24-dimensional replays from the orientation audit. The input bins and independent exact integer contraction in the certificate give:
\[
 (-8.161,-8.159)10^{-53}\ni P,\qquad
 (8.485,8.487)10^{-53}\ni\widehat\delta,\qquad I_{\rm vac}>0.978.
\]
This is an actual signed angular average including the two truly coupled spectators, rather than a single fixed angle. It removes the roughly \(10^{-28}\) aligned signal scale without making the raw form zero. Normalization by \(E_W A>0\) preserves these signs. These values do not bound the unrestricted exterior.

## Exact continuation to the two full marked Haar links

For variable radii the raw signed folded rows are center-even, homogenizable to degree six in the quaternion of each marked link (two minors plus the clover); a vacuum can be homogenized to degree four. Independent angular averaging at each radius kills odd powers of the vector part. The remaining even powers reduce to a polynomial in \(x=b^2\) of degree at most three per mark, since each factor is \(b^{6-2k}(1-b^2)^k\). This uses independent orientations before forming \(P,\widehat\delta\). Conditional pure-Wilson law of \(x\) is Beta(1/2,3/2) tilted by \(\cosh(6\beta\sqrt{x})\), common to both marks. Their radial pure-Wilson weights are independent for this four-link conditional because all their individual staples are identities and no pair of marks shares a Wilson plaquette. The common weight does not remove the fermion dependence, which stays inside every signed row.

If \(m_k=E[x^k]\), the two Gaussian nodes are the roots of \(x^2-sx+p\) for
\[
 s=\frac{m_0m_3-m_1m_2}{m_0m_2-m_1^2},
 \qquad p=\frac{m_1m_3-m_2^2}{m_0m_2-m_1^2}.
\]
This polynomial is orthogonal to \(1,x\); division of any cubic by it proves exactness once weights match \(1,x\). The denominator is strictly positive for the non-degenerate positive tilted measure. An outward 120-place construction at the physical \(\beta=4\log36\) gives nodes \(0.9092183611091605,0.9791822559434344\) and weights \(0.19235043284545056,0.8076495671545495\), with four directed moment checks. Combining the two radial nodes at each mark and the three angles needs twelve native conditional cases, not an approximate four-link angular-vs-radial grid. This structural reduction and the fixed-radii replay are established here; full variable-radius numeric combination is a separate check.
