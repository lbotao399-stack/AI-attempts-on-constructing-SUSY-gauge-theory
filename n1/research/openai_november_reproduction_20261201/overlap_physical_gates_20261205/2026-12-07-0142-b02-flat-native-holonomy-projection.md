# B02: exact native Pfaffian holonomy integration restores a positive flat-subgroup space

This is a genuine calculation for a specified restricted flat Cartan subgroup law, not a formal Fock analogy and not the unrestricted hard-collar Gibbs law. Retain the full literal massless adjoint AP overlap Pfaffian and the genuine half-supported transported gauge-singlet bilinears of 01:12. Fix the noncentral spatial toron link \(\exp(\omega T_3/N)\), \(0<\omega<\pi\), in direction 1 and the identity in the other spatial directions. Take all temporal links identity except the fixed original AP seam, on which the common link is \(\exp(\theta T_3)\). Integrate this common seam variable over the centralizer \(U(1)\) Haar measure and weight it by the actual native Pfaffian. Since every plaquette is identity, the original Wilson action and admitted smooth plaquette collar factor are constant on this flat family. Fundamental angle period \(4\pi\) pushes Haar to ordinary uniform measure on \(z=e^{i\theta}\) in the adjoint. This subgroup law is not claimed to be an ambient conditional probability obtained by assigning positive mass to the Haar-null exactly flat locus.

Choose the reflected slices on opposite sides of the other cut, with odd separation \(r\asymp N\) bounded away from 0 and N. Charged spatial momenta are shifted by \(\pm\omega/N\) in direction 1; thus they never have q=0. Neutral color is independent of \(\theta\) and AP in time. All actual massless overlap histories in this family are invertible; the oriented Pfaffian is positive. Gauge-invariant markings use the charged spectral projectors of the positive-slice spatial Wilson loop, exact adjoint transports on that slice, and fixed scalar momentum smears as in 01:12. None of the tests selects or depends on \(\theta\).

## Actual native Pfaffian as a Laurent polynomial times a controlled analytic factor

On a charged sector, the spin determinant of the free momentum overlap symbol \(D=(1+(W+i\gamma\cdot\sin p)/\rho)/2\) is \(a(q,p)^2\), where \(a=(1+W/\rho)/2\); p denotes time momentum and q spatial momentum. By the real adjoint Majorana decomposition, the charged real doublet contributes the ordinary complex charged Dirac determinant. Precisely, the skew Majorana form has a single off-diagonal block between the two conjugate one-dimensional charged color representations, and its Pfaffian is, up to constant orientation, the determinant of one of them including the constant spin charge factor. Positivity determines orientation, and the neutral contribution is independent of \(\theta\). It therefore suffices to compare \(\prod_{q,p}a(q,p)^2\) on, say, the + sector with time \(p=(2\pi(n+1/2)+\theta)/N\).

For q in a fixed small ball about zero, set \(E(q)=\operatorname{arsinh}|\sin q|\) and \(B(q,p)=2(\cosh E-\cos p)\). The real-positive quotient \(a/B\) extends to a nowhere-zero analytic periodic function of p in a fixed strip around the real circle, uniformly through q=0. Near p=0 this follows by rationalizing \(a\), using \(\rho^2-W^2=(\cosh E-\cos p)(\cosh E+\cos p)\), where W is negative and \(\rho-W\) stays nonzero. The quotient there is \((\cosh E+\cos p)/[4\rho(\rho-W)]\); there is no singularity at the cancelled physical pole. Away from p=0 use the original \(a/B\) and real-axis compactness, including the p≈π region where there is no physical doubler. For q outside the small ball, \(a\) itself has a nowhere-zero analytic extension in a uniform strip by the free Wilson gap and uniqueness of the physical real momentum zero at \((q,p)=0\), \(0<M<2\). These functions have uniform analytic strip logarithms on a possibly smaller strip: they are positive real on the real axis and hence have zero winding for the periodic logarithm. A standard uniform Fourier-coefficient estimate for an analytic periodic function (shift the integration line in the strip) shows that the shifted N-point sum of its log differs from its constant-mode average times N by \(O(Ne^{-cN})\), uniformly for \(\theta\). Summing the \(O(N^3)\) spatial modes gives \(O(N^4e^{-cN})\).

The one remaining factor is exact:
\[
 \prod_{p=(2\pi(n+1/2)+\theta)/N}
    2(\cosh E-\cos p)
      =e^{NE}(1+z e^{-NE})(1+z^{-1}e^{-NE}),
\]
as follows from the two root-of-unity products. Thus the literal positive native Pf weight, up to a \(\theta\)-independent positive scalar, is
\[
 {\cal P}(z)\exp(O(N^4e^{-cN})),\qquad
 {\cal P}(z)=\prod_{\text{low }q\text{ of charge }+}
       (1+r_q z)^2(1+r_q z^{-1})^2,\quad r_q=e^{-N E(q)}.
\]
The multiplicities are from the literal four-spin determinant, not a replacement continuum thermal model. All Laurent coefficients of \({\cal P}\) are nonnegative. Uniformly \(\sum_q r_q\le C_\omega\) by the lattice shifted momentum shell sum; in the chosen small ball \(NE(q)\gtrsim |2\pi n+\omega e_1|\). Consequently \(1\le \int{\cal P}\le {\cal P}(1)\le C_\omega\). Also \(r_q\le e^{-c_\omega}<1\) uniformly on all charged low modes, and the fixed near-zero charged mode \(q=\omega e_1/N\) has \(r_q\ge c_\omega'>0\).

## Original two-pole readout and actual projection

The same charged residue calculation as 01:12, but with the original full variable angle \(\theta\), gives, for charge \(\sigma=\pm1\),
\[
 K_\sigma(r;q)=\alpha(q)\left[
 \frac{e^{-Er}}{1+r_q z^{-\sigma}}P(n_q)
 +\frac{z^\sigma e^{-E(N-r)}}{1+r_q z^\sigma}P(-n_q)
 \right]+O(e^{-c\min(r,N-r)}),
\quad n_q=\widehat{\sin q}.
\]
Indeed on the infinite time line the future pole is positive and the past pole negative. In the twisted image sum a winding by \(\ell\) carries \((-z^{-\sigma})^\ell\). Summing \(\ell\ge0\) gives the first displayed term, while the negative residue and the backward AP image sign cancel at \(\ell=-1\), leaving \(z^\sigma\) and the second denominator. At \(z=-1\) this explicitly reproduces the negative backward pole in the obstruction; it has not been dropped or made positive before integrating. Uniformity of the analytic contour remainder is identical to 01:12.

Take any two charged raw integer spatial labels \(n_+,n_-\) in a sufficiently small momentum ball, with \(n_++n_-\ne0\) modulo N. This eliminates all same-half Wick contractions of their two fields by translation. Gauge-invariant test spaces are the two transported fields in the respective charged eigenlines of the spatial Wilson loop, contracted at the common anchor, with arbitrary \(4\times4\) spin tensor and the fixed spatial smears tailored to the fixed spatial toron. All projectors and transports lie in a single half slice; \(\Theta\) provides the conjugate reflected smear. Contracted colored lines yield the positive conventional normalization of conjugate charges. Cross Wick terms factor as the tensor product of the two displayed matrices; the correctly reversed reflected order has no extra relative sign. Different ordered momentum pairs remain orthogonal because translated fixed subgroup fields give momentum-diagonal crossed pairings, and charges label the two fields unambiguously. These facts hold even for the exponentially small momentum-diagonal contour corrections.

For any of the four forward/backward branch choices, the Pf-weighted scalar coefficient in the Gram, after dropping only the controlled analytic error, is a positive scalar proportional to the constant Laurent coefficient of
\[
 z^j\,\frac{{\cal P}(z)}
  {(1+r_{q_+}z^{\ell_+})(1+r_{q_-}z^{\ell_-})},
 \qquad j\in\{0,1,-1\},\quad \ell_\pm\in\{1,-1\}.
\]
The conjugate charge − spatial mode has the same E as the charge + mode with reversed raw momentum label, and therefore its denominator is a factor of the very same \({\cal P}\). The two selected factors occur with sufficient multiplicity, even without tracking multiplicities across degenerate shells. After division the Laurent polynomial still has nonnegative coefficients, so its constant coefficient is nonnegative even when the fixed-history readout was negative or complex. It is at least one for \(j=0\). For \(j=\pm1\) it is uniformly positive: use either power of the fixed near-zero factor of the prescribed sign; at most two matching factors are removed, and the excluded condition \(n_++n_-=0\) prevents both removals from touching a single spatial mode of that charge + determinant. Hence there remains a coefficient at least \(c_\omega'\). Dividing by the physical normalization, uniformly comparable to \(\int{\cal P}\), preserves the margin. This proves strict positivity for all 16 spin directions per allowed pair, because the four positive branch tensors are complementary orthogonal projector products.

The exact time residue amplitudes in the two-leg test are uniformly bounded above and are bounded below by \(\exp(-C\varepsilon N)\) for \(|q_\pm|\le\varepsilon\). Choose a fixed sufficiently small \(\varepsilon\) so this lower bound dominates the \(O(N^4e^{-cN})\) uniform determinant-relative and contour corrections (all denominators are bounded away from zero). The true original subgroup normalized Gram is then positive on \(\Theta(N^6)\) distinct allowable non-cancelling pairs, all 16 spin channels, with margin \(c\exp(-C\varepsilon N)\). Alternatively restrict the integer momenta to \(O(\log N)\) for a power-law lower margin and a growing \(\Theta((\log N)^6)\) subspace; any fixed finite mode set has an order-one margin. This includes the exact 01:12 test with one forward + and one backward − spin projector: its negative \(z=-1\) fixed-history value becomes strictly positive after integrating the original native Pf-weighted holonomy, with a cutoff-uniform positive bound at those two fixed integer modes.

This demonstrates an actual Gauss/Fourier projection mechanism on a nontrivial temporal subgroup with the literal Pfaffian, both pole residues, and the same genuine one-half observables. It does not describe the effective temporal holonomy weight after nonflat full-law integration, nor prove reflection positivity on the unrestricted hard collar or count as B02 credit.
