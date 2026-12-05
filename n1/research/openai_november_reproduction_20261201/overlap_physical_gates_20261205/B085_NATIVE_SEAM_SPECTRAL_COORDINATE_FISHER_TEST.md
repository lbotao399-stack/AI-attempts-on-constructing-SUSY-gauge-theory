# Conditional native seam spectral-coordinate test via paired Fisher integration

Complement to OVERLAP_NATIVE_SEAM_PHASE_SPECTATOR_TRANSVERSALITY.md and the one-chiral-terminal quartet comparator. Work on the exact same Haar-disintegrated native seam angle, with a genuine original positive spectator density \(w(\phi)\,d\phi/Z\), retaining spectral exterior and all ordered high contact factors. For an actual differentiable signed local spectral coordinate \(f(\phi)\) (not the nonsmooth smallest absolute singular value across crossings), choose a real smooth test \(g\) vanishing at the boundary of an actual local arc. Then exact integration by parts gives
\[
 \mathbb E_w[g f']= -\mathbb E_w\big[f(g'+g(\log w)')\big],\qquad
 \mathbb E_w[f^2]\ge
 \frac{|\mathbb E_w[g f']|^2}
 {\mathbb E_w|g'+g(\log w)'|^2}.
\]
Use the quotient on the positive actual density and require a finite denominator; the undivided form is \(\int |(gw)'|^2/w\). Thus signed averaged transversality and a Fisher bound suffice; a pointwise upper angular drift or a positive pointwise gap is not necessary. On a circle with positive smooth full density, \(g=1\) gives \(\mathbb E_w[(\log w)'^2]=-\mathbb E_w[(\log w)'']\), so the drift can be traded for the actual curvature of the density. On an arc, the cutoff score and its boundary contribution cannot be discarded; use the identity
\[
 \mathbb E_w[(g'+g(\log w)')^2]=
 \mathbb E_w[g'^2-g^2(\log w)'']
\]
for a smooth compactly supported \(g\), or verify it by an undivided limit if \(w\) vanishes. No independent angle-law or exterior resampling is used.

At ambient lattice scaling, averaged signed sensitivity of order \(a=N^{-1}\) and actual score cost \(O(N^3)\) give the desired second-moment floor \(cN^{-5}\) from the model. Actual cost \(O(\beta N^3)\) yields only \(cN^{-5}/\beta\); the logarithmic deficit is real unless another scale or cross-correlation wins. A possible application is a fixed chirality-paired scalar component of an analytically continued low effective matrix. Such a component must control the literal target response, and its expectation may vanish under true symmetries. The high spectator contacts and source normalization must remain inside all expectations; if their extra Fisher term is unbounded the criterion has not been verified. This is a scoped sufficient test, not proof of an ambient lower bound or of a new tower/score gate.
