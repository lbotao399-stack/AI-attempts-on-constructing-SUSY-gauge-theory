# Off-resonant scalar transport into the original marked slots

At a fixed original bare mass write the positive physical Gauss/AP transfer as \(X=K_{\rm kin}^{1/2}(vF)K_{\rm kin}^{1/2}\), \(Z=\operatorname{Tr}X^N\). The literal scalar derivative is \(X'=X^{1/2}\widehat H X^{1/2}\), with \(\widehat H\) the bounded polar image of the one-slice hole number (thermal_connected_scalar_variance.md). Set \(H=\widehat H-\operatorname{Tr}(X^N\widehat H)I/Z\). No change of partition, masses, current kernels, thermal orientations, or Gauss projection occurs below.

## Both arcs of the bulk derivative sum exactly

With \(\xi_{ij}=\log(\lambda_i/\lambda_j)\) in the original transfer spectrum, let \(\chi\) be smooth even, zero on \([-1,1]\) and one outside \([-2,2]\). Set
\[
 (H_{\rm hi})_{ij}=\chi(\xi_{ij}/\Lambda)H_{ij},\qquad
 C_{ij}=-{(H_{\rm hi})_{ij}\over 2\sinh(\xi_{ij}/2)}.
\]
Use zero at \(\xi_{ij}=0\). Then \(C^\dagger=-C\) and the exact high scalar slot is \(X^{1/2}H_{\rm hi}X^{1/2}=[C,X]\). It is bounded: in variable \(y=\xi/\Lambda\), the multiplier defining \(C\) is \(O(1/(\Lambda |y|))\) away from the cutoff, its derivative is \(O(1/(\Lambda y^2))\) for \(|y|>2\), and the transition costs \(O(\Lambda^{-1})\) in \(H^1(dy)\) when \(0<\Lambda\le1\). The derivative estimate follows from boundedness of \(z^2\cosh(z)/\sinh^2(z)\). Scale-invariant Fourier \(L^1\) and modular unitary conjugation give \(\|C\|\le C_\chi\|H\|/\Lambda\).

A full unmarked run gives
\[
 \sum_{j=0}^{\ell-1} X^j[C,X]X^{\ell-1-j}=[C,X^\ell].
\]
Thus for literal marked kernels \(S_A,S_B\) the high bulk derivative of \(\operatorname{Tr}(X^aS_AX^bS_B)\) is exactly
\[
 -\operatorname{Tr}\big(X^a[C,S_A]X^bS_B+
 X^aS_AX^b[C,S_B]\big).
\]
This follows by trace cyclicity for the full commutator and also holds with more marked blocks. Each centered time shift uses its own original run lengths. The vacuum derivative of this split is exactly zero. Original scalar derivatives inside a marked block remain in the marked derivative. No projection is differentiated and no inverse is applied to an unfiltered vector.

The finite spectral algebra above makes no claim about a mass window. The unbounded-mark passage below uses the original Casimir donor on \(\beta\ge4\) and \(-1/2592\le m\le0\). On that domain the argument passes from finite physical spectral compressions to the heated trace at fixed \(N\). For a literal single marked slot \(S=X^{1/2}AX^{1/2}\), the one-sided Schatten estimate of signed_mass_high_band_localization.md at exponent \(2N\) bounds \(X^{1/2}A\) and \(AX^{1/2}\) using the original CAR and the explicit Casimir moment of order \(N\), and hence bounds \(S\) in Schatten \(N\). Bounded mark groups are direct; unchanged additional heat factors can be included in the marked block, with reciprocal Schatten exponent equal to its total clock divided by \(N\). Bounded \(C\) compressions converge strongly with adjoints, and multiplication against the heated Schatten factors implies trace-norm convergence of the complete word. This retains unbounded electric components with the original normalization, and gains removal of the unmarked slot count, at cost \(O(\Lambda^{-1})\). It re-expresses rather than discards the high-scalar boundary contribution left by the earlier clock localization.

## Symmetric contact and the odd relative multiplier

For a genuine single-slot mark with the documented derivative structure
\[
 S=X^{1/2}AX^{1/2},\qquad S'=X^{1/2}(\{\widehat H,A\}/2+L_A)X^{1/2},
\]
combine the high part of the symmetric contact with the transported bulk term. This structure follows for the canonical ordered-pin spatial multiplier from \(\dot L=LH_0/2\) in near_pole_spatial_sum_and_marked_mass_response.md; do not assume it for an entire grouped-width current kernel. \(L_A\) is the actual explicit relative correction, including required pin and force derivatives. On a finite spectral section the combined correction is exactly
\[
 X^{1/2}\{H_{\rm hi},A\}X^{1/2}/2-[C,S]
 =X^{1/2}[B,A]X^{1/2},\qquad
 B_{ij}=\tfrac12\coth(\xi_{ij}/2)(H_{\rm hi})_{ij}.
\]
Indeed \(1/2+e^{-x/2}/(2\sinh(x/2))=\coth(x/2)/2\) and \(1/2-e^{x/2}/(2\sinh(x/2))=-\coth(x/2)/2\). The relative multiplier is **odd**, unlike a scalar average. It approaches opposite limits as \(\xi\to\pm\infty\), so cannot be controlled by an ordinary Fourier \(L^1\) multiplier argument. The infinite-dimensional identity is read in the heated trace via the original left side; this does not assume boundedness of bare \(B\). \(L_A\) remains separate. Other contacts may simply be kept as their literal marked derivative minus \([C,S]\).

At a true numerator root the exact frozen residual can be differentiated row by row this way and contracted with the independent unchanged \(d\)-history. What remains is a signed estimate of the complete marked pairing at the actual Wronskian scale, along with the low-scalar contribution. Neither a slope sign nor a mass bracket nor new score follows from transport alone.
