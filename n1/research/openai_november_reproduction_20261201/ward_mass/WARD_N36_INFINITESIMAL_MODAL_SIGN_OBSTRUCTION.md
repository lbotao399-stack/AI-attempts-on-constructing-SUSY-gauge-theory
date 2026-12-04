# Opposite full Ward signs at arbitrarily small curvature: two pure temporal Fourier modes

Keep the exact original heavy AP Wilson–Majorana operator at \(N=36,m=-1/2\), both spatial source sums, and all 36 temporal origins averaged before the determinant, as in WARD_N36_EQUAL_PF_REFLECTION_ORBITS.md. Fix a single spatial bond in direction one with the same Cartan axis and support as there, at each time. Instead of the previous finite amplitude schedule choose the periodic real profile
\[
  U_1(t)=\exp[\epsilon u_t n],\qquad u_t=\cos(2\pi j t/36),\qquad j\in\{1,\ldots,17\}.
\]
All other links remain flat, \(n\) is a fixed unit imaginary quaternion, and \(\epsilon\) is the fundamental angle. These profiles are individually invariant under actual gauge time reflection. Their adjoint line in direction \(n\) is exactly neutral. All marked E/B colors lie on that line for every \(\epsilon\); the charged-color sea enters only through the actual oriented Pfaffian. The Pfaffian is positive for small \(\epsilon\) by analytic continuity from the same invertible flat field. A common factor per raw row does not affect either determinant sign.

The same literal full clover profiles on this bond are
\[
 E_t=\sin[\epsilon(u_{t+1}-u_t)]+\sin[\epsilon(u_t-u_{t-1})],\qquad
 B_t=\sin(\epsilon u_t),
\]
with the signed spatial/electric supports and spin projections specified in the parent packet. Since the trigonometric functions are analytic and odd, each divided row is \(\epsilon^2\) times its leading profile correlation plus \(O(\epsilon^4)\). For \(\theta=2\pi j/36\), the leading origin-averaged profiles in order \((EE,EB,BE,BB)\), at stencil lag \(h\), are
\[
 \left(2\sin^2\theta\cos h\theta,\ -\sin\theta\sin h\theta,\
 \sin\theta\sin h\theta,\ \tfrac12\cos h\theta\right).
\]
The signs in the two cross slots are opposite; they must be multiplied by the distinct native spin traces before taking the full electric/magnetic slope sums and differences. All three center/shifted lags 11,12,13 are taken from the same field. At \(j=9\) the two shifted diagonal profile correlations vanish (\(\cos h\pi/2=0\) for odd \(h\)); the leading determinant vanishes, although the orientation need not.

Feeding these profiles into the exact signed AP Fourier sum, the first determinant coefficients (of \(\epsilon^4\), **before** the common \(36^{-6}\)) are:
\[
\begin{array}{c|rr}
j & P/\epsilon^4 & \widehat\delta/\epsilon^4\\ \hline
1 & -8.244980436027835\,10^{-15} & 2.316113288816967\,10^{-14}\\
17 & 3.294421064192574\,10^{-15} & 7.871869931121826\,10^{-14}.
\end{array}
\]
All four strict signs follow from the exact integer interval enclosures printed in the verifier. For the other individual modes \(j\ne9,17\), the leading \(P\) is also strictly negative at this cutoff; no uniform orientation statement is made. These are no-momentum-discard AP sums in the earlier, independently checked Clifford/source convention. Because the first coefficients are strict, the actual full divided signs (and the signed unnormalized signs) are opposite with orientation positive for every sufficiently small positive amplitude in each of these two profiles.

The full pure-Wilson action of a profile is
\[
 {\cal E}_j(\epsilon)
 =\sum_{t=0}^{35}\left[4(1-\cos(\epsilon u_t))
                 +1-\cos(\epsilon(u_{t+1}-u_t))\right]
 =36(1+\sin^2(\pi j/36))\epsilon^2+O(\epsilon^4).
\]
The four spatial plaquettes incident to the bond give the first term; the temporal plaquettes give the second. On a sufficiently small positive neighborhood each action is strictly increasing since its first positive Taylor coefficient is quadratic. Therefore for **every sufficiently small common positive action**, pick unique small amplitudes in the two profiles to realize it exactly; the sign contrast remains. This supplies equal-action, reflection-invariant counterexamples arbitrarily near flat links, with arbitrarily small maximum plaquette chord and positive Pfaffian, not merely two fixed finite-amplitude examples. The exact Pfaffian amounts need not agree between frequencies. It rules out using arbitrarily strong local admissibility, very small total Wilson action, and time reflection as pointwise grounds for assigning the sign of the original heavy \(P\). It does not obstruct a signed integration proof using actual relative probabilities and the full unrestricted pair of propagations. No score claim.

## The sign is not preserved by retaining only individually admissible modes

Take one real field with
\[
 u_t=\cos(4\pi t/36)+\sqrt{11/20}\,\cos(20\pi t/36)
\]
in the same geometry (modes 2 and 10). The leading averaged **rows**, not determinants, add with weights \(1,11/20\): temporal orthogonality kills all leading cross terms between different frequencies in each of the four profile correlations. Both isolated modes have strictly negative leading \(P\) and positive \(\widehat\delta\). Nevertheless the one combined field has **positive** \(P/\epsilon^4\) coefficient \(7.657856179629334\,10^{-14}\) and positive \(\widehat\delta/\epsilon^4\) coefficient \(6.353231914025817\,10^{-14}\), before \(36^{-6}\). The exact AP interval replay verifies all six signs. A filter that keeps modes judged correct in isolation is therefore not enough even on these infinitesimal one-bond histories: the determinant cross terms between their *averaged rows* decide the sign. Exact action matching to either negative pure mode is possible again by radial adjustment. This does not assert a continuum frequency scaling for mode 17 or any all-cutoff physical signal.
