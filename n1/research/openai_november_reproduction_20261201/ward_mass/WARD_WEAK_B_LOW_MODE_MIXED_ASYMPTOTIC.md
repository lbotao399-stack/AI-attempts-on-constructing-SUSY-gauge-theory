# Fixed low harmonics do not cancel the leading weak-magnetic mixed row

Continue the [native mixed-clock coefficient](WARD_N36_WEAK_B_MIXED_CLOCK_CERTIFICATE.md). In the weak static \(23\) field take finitely many fixed nonzero Fourier labels \(n\), \(k=2\pi n/N\) along the same axis (reality pairs \(k,-k\)). At joint order \(\eta^2s^2\), one magnetic source factor at \(k\) and one static valence insertion must return to zero spatial momentum because the electric pulse insertions and endpoint marks are uniform. Hence distinct labels add with squared Fourier amplitudes; choosing relative phases cannot tune down this part of the native mixed scalar row.

For one cosine harmonic in the original normalization, at \(a=1/2\) the small-\(k\) coefficients of the ordered AP convolution \(H_{0k}(1)\) can be written
\[
 H_{0k}(1)=h_1\gamma_3+h_2\gamma_0\gamma_3
                 +i h_3\gamma_2\gamma_3+i h_4\gamma_0\gamma_2\gamma_3 .
\]
In the infinite-time reference,
\(h_1=2/3+O(k^2)\), \(h_2=O(k^2)\),
\(h_3=-10k/9+O(k^3)\), \(h_4=2k/3+O(k^3)\).
These follow by Fourier extraction from the numerator
\((a-\cos p_0-i\gamma_0\sin p_0)(A-\cos p_0+i\gamma_0\sin p_0+i\gamma_2\sin k)\)
over \(d_0 d_k\) with \(A=a+1-\cos k\) and
\(d_k=(A/a)d_0+(2+a-a^{-1})(1-\cos k)\).
At \(k=0\), the coefficient of \(d_0^{-2}\) at nonnegative lag \(h\) is
\[
 K_h=a^h(h+1+2a^2/(1-a^2))/(1-a^2)^2.
\]
In particular the last two first derivatives are \(aK_1-(K_0+K_2)/2\) and \((K_0-K_2)/2\). This calculation uses both spatial directions of the original Wilson spin vertex. Finite AP wrap of the short convolution is exponentially small with polynomial prefactor, and the long read retains the original two AP arcs, whose reverse is smaller by the thermal separation \(N-2t-O(1)\).

Inserting these coefficients in the two ordered endpoint traces cancels the leading \(O(k)\) term of the polarized spin trace, but leaves the scalar trace at \(-2k\,e^{-\omega(k)\ell}/3\) before the magnetic Fourier and leaf factors. With the same central clock and Wilson residue conventions this yields, for \(n\) fixed and no redefinition of the original rows,
\[
 U_2\sim 4 k^2 e^{-\omega(k)t}/N>0,\qquad
 U_1=O(k^4 e^{-\omega(k)t}/N)+\text{exponentially smaller AP terms}.
\]
Thus a finite superposition of these low harmonics cannot cancel its leading scalar mixed coefficient by changing phases. This statement does not cover harmonics increasing with \(N\), more general backgrounds, or the complete Haar complement.

The two source placements add exactly: \(G_q(h)^\dagger=\gamma_5 G_q(-h)\gamma_5\), and for the ordered convolution \(H_{0q}(u)^\dagger=-\gamma_5H_{q0}(-u)\gamma_5\). Conjugating one trace and applying time reflection \(\gamma_0\mapsto-\gamma_0\) flips \(\Gamma_E\) once, not \(\Gamma_B\), with cancelling readout factors. Thus the second trace at \(-u\) equals minus the complex conjugate of the first at \(u\). The two imaginary Fourier coefficients and opposite leaf signs make their weighted real contributions equal. This keeps the exact AP wrap sign. In the heavy direct-pole leading limit the weak magnetic rows obey \(c_1^B/c_2^B\to-1\) and \(M_1/(-M_2)\to1\); the positive mixed \(U_2\) and relatively \(O(N^{-2})\) \(U_1\) preserve the **wrong** leading orientation for the finite low-mode family, not a correction to the unrestricted result.
