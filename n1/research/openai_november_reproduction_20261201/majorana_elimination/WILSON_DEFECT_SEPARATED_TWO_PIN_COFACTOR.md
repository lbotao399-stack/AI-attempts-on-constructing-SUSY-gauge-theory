# Off-defect decay for a separated signed two-pin cofactor

The [paired defect-Schur envelope](WILSON_DEFECT_PAIRED_COFACTOR_ENVELOPE.md) removes the inverse pole of a single physical two-pin insertion. It can also retain some of the **actual separation** without requiring a defect gap or replacing the signed sea.

Use \(K=D^\dagger D=\begin{pmatrix}A&B\\B^\dagger&C\end{pmatrix}\), good/bad sites as in the [squared split](WILSON_BAD_SITE_SQUARED_SCHUR_AND_DIRICHLET_EDGE.md), with \(a_0 I\le A\le b_0 I\) and \(S=C-B^\dagger A^{-1}B\). Set
\[
 Z=\binom{-A^{-1}B}{I},\qquad KZ=\binom0S,\qquad
 (DZ)^\dagger(DZ)=S .
\]
Thus \(DZ S^{-1/2}\) is an isometry away from a zero. The exact identity for the propagator is
\[
 D^{-1}=P_G A^{-1}P_G D^\dagger
      + Z S^{-1/2}(DZ S^{-1/2})^\dagger .
\]
Keeping the isometry avoids use of **two** inverse defect factors on one cofactor. Let \(\mu_j\) be the square roots of the defect paired eigenvalues, ordered increasingly. Multiplying the defect part by the magnitude of the actual Pfaffian now costs only \((\det A)^{1/4}\prod_{j\ge2}\mu_j\), instead of an apparent divergence proportional to \(\mu_1^{-1}\) after multiplying the Pfaffian.

More explicitly, for spatial-time site sets \(X,Y\) (spin/color unrestricted), with \(q=(b_0-a_0)/(b_0+a_0)<1\), the good inverse power-series truncation yields
\[
 \begin{split}
 \|P_X P_G A^{-1}P_G D^\dagger P_Y\|
 &\le \frac{\|D\|}{a_0}\,q^{\lceil({\rm dist}(X,Y)-1)_+/2\rceil},\\
 \|P_X Z\|
 &\le C_{a_0,b_0}\,q^{\lceil({\rm dist}(X,\mathcal B)-2)_+/2\rceil}.
 \end{split}
\]
Here \(\mathcal B\) is the bad site set; \(B\) has range at most two, \(D^\dagger\) range one, and \(I\) in the lower block of \(Z\) is counted when \(X\) meets \(\mathcal B\). The power series bounds whole projected operator norms, not entrywise sums amplified by the cardinalities of \(X,Y\). Since \(\gamma_5 D\gamma_5=D^\dagger\) and the site projections commute with \(\gamma_5\), \(\|P_XD^{-1}P_Y\|=\|P_YD^{-1}P_X\|\); use the better of the two defect bounds. Thus for unit pins supported respectively in \(X,Y\) the magnitude of the actual unnormalized cofactor is bounded by
\[
 (\det A)^{1/4}\left[
 C_1 \Big(\prod_j\mu_j\Big)q^{\lceil({\rm dist}(X,Y)-1)_+/2\rceil}
 + C_2 \Big(\prod_{j\ge2}\mu_j\Big)
 q^{\lceil(\max({\rm dist}(X,\mathcal B),{\rm dist}(Y,\mathcal B))-2)_+/2\rceil}\right].
\]
Charge conjugation matrices in the Majorana pin do not change a site norm. If no defect exists the second term is absent. At an exact zero the bound extends by continuity of the cofactor and the cancellation of \(\mu_1\) in the second term; if multiple paired defect modes vanish that term vanishes as well. Actual original clover/source norms multiply this estimate in contractions, without dropping the AP seam.

The structure separates good direct propagation from propagation supported by defects and pays distance on whichever pin is farther from defects. It does not bound the sign of that defect term, does not give a product of the two pin-to-defect distances (using two inverse powers would be unsafe), and does not pay the probability of defects near both propagated sources or establish a lower scale for the **actual** signed current. These are the remaining ingredients for improving the common envelope before a heavy Ward assertion.
