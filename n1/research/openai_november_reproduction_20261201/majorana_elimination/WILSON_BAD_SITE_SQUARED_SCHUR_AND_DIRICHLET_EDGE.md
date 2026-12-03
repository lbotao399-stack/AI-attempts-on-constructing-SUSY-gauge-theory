# A Dirichlet Wilson compression can generate an exponentially soft edge

The [configuration-wise plaquette gap and defect rank](WILSON_HEAVY_PLAQUETTE_GAP_AND_DEFECT_RANK.md) bounds the norm of \(D\psi\) for vectors \(\psi\) supported off the bad sites. It does **not** lower-bound the singular values of the compressed first-order Wilson matrix \(P_GDP_G\); projecting the output can delete precisely the term enforcing the gap. This matters for any claim of a uniformly invertible Majorana bulk Pfaffian after freezing or excising defects.

Take exactly flat links, \(m=-1/2\), periodic spatial boundary and AP time on the original torus. Keep the full spatial slice but restrict time to \(\ell\) consecutive sites (cut the two boundary hopping couplings). In spatial momentum zero, on one \(\gamma_0\) spin sector the compressed Wilson operator is \(aI-T_+\) with \(a=1+m=1/2\) and \(T_+\) the nilpotent forward shift. With \(\psi_j=a^j,\ j=0,\ldots,\ell-1\), the first \(\ell-1\) outputs vanish and the final output has magnitude \(a^\ell\). Thus
\[
 \sigma_{\min}(P_GDP_G)\le
 \frac{a^\ell}{(\sum_{j=0}^{\ell-1}a^{2j})^{1/2}}\le2^{-\ell}.
\]
Tensor with any fixed color and spin vector in that sector; the opposite chirality gives the other edge. The AP seam still fixes the original full torus, which has gap at least \(1/2\) at flat links by the exact Fourier singular value. This is a compression artifact in an actual configuration, not evidence of a small full Dirac gap.

## Use the squared operator for bulk integration, retain the Pfaffian sign separately

Write \(K=D^\dagger D=\begin{pmatrix}A&B\\B^\ast&C\end{pmatrix}\) on good/bad sites, \(A=P_G K P_G\). If \(\epsilon_{\rm loc}\le\epsilon_0<1/120\) on the good sites, the same rank proof supplies \(A\succeq a_0 I\), \(a_0=1/4-30\epsilon_0>0\), irrespective of the behavior of the first-order compression. Put \(S=C-B^\ast A^{-1}B\). Away from an exact zero,
\[
 K^{-1}=
 \begin{pmatrix}A^{-1}&0\\0&0\end{pmatrix}
 +\binom{-A^{-1}B}{I}S^{-1}\binom{-A^{-1}B}{I}^{\!*},
 \qquad D^{-1}=K^{-1}D^\dagger.
\]
Thus all possible inverse amplification is in the compressed defect term with its **complete boundary dressing** (the raw block \(C\) is not the effective defect). The positive bulk inverse has exponentially decaying entries uniformly. Indeed \(\|A\|\le b_0=(15/2)^2\) by the Wilson unit-shift bound; use \(A^{-1}=c_0^{-1}\sum_{n\ge0}(I-A/c_0)^n\), \(c_0=(a_0+b_0)/2\), ratio \(q=(b_0-a_0)/(b_0+a_0)\). Each factor has range at most two. For lattice distance \(d\) the matrix element is bounded by \(a_0^{-1}q^{\lceil d/2\rceil}\). This also localizes the bulk dressing of \(B\) without treating artificial Dirichlet edge modes as physical.

For the skew Majorana operator \(\mathcal C D\) with fixed unitary charge conjugation matrix, the absolute Pfaffian is \((\det A\,\det S)^{1/4}\). This is only a magnitude identity; the **native signed Pfaffian** still needs independent orientation/spectral-flow control in a chart or exact skew cofactor evaluation, especially at zeros. The defect split gives a controlled local positive bulk and a precise location for the nonuniform source/vacuum remainder. It does not compare the distribution of defect spectra in the actual signed ensemble or imply the original Ward sign.

There is a precise finite-field sign recovery **if** the bulk squared gap is certified along a real mass path and the defect roots can be isolated with multiplicity. At a root \(m_0\), \(\det A(m_0)>0\) so \(\operatorname{ord}_{m_0}\det S=\operatorname{ord}_{m_0}\det K\). For the real Pfaffian analytic in \(m\), \(\det K=\operatorname{Pf}(\mathcal C D)^4\) up to the fixed unit normalization. The Pfaffian changes sign precisely when \(\operatorname{ord}\det S/4\) is odd. Start from the positive-mass orientation (no zero for \(m>0\), because the Hermitian part of \(D\) is \(m+W\)). This is a root-counting prescription, not a way to read the sign from a single positive \(K\). The plaquette inequality by itself may not give a bulk gap near \(m=0\), so the prescription needs an independently verified path chart or a complementary direct skew certificate.
