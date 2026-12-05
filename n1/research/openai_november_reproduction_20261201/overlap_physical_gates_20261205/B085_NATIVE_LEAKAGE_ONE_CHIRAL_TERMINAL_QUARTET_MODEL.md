# Model check: a missed balanced quartet under a single chiral terminal channel

This is an exact algebraic comparator for one ambient susceptibility subproblem, not a claim about the native gauge-induced spectrum. For \(0<|x|\le1\), set \(K_f=x^{-1}\begin{psmallmatrix}0&I_2\\I_2&0\end{psmallmatrix}\), \(D=(I+iK_f)^{-1}\), and \(P=\operatorname{diag}(I_2,0)\), with the real skew charge matrix \(C=\operatorname{diag}(J_2,J_2)\), \(J_2=\begin{psmallmatrix}0&1\\-1&0\end{psmallmatrix}\), and \(\Gamma=\operatorname{diag}(I_2,-I_2)\). Then \(\operatorname{Re}D=D^\dagger D\), \(K_f\) is odd for \(\Gamma\), and its compressed terminal block vanishes. Choose the Pfaffian orientation positive on regular configurations. Directly,
\[
 |D|=\frac{|x|}{\sqrt{1+x^2}}I,\quad
 T=|\operatorname{Pf}(C(D+\tau P))|=(1+\tau)\frac{x^2}{1+x^2},\quad
 L_{\rm miss}=\frac{2\tau}{1+\tau}\frac{1}{x^2},\quad
 T L_{\rm miss}=\frac{2\tau}{1+x^2}.
\]
The target's weighted numerator has a finite nonzero limit through \(x=0\). It is therefore not legitimate to discard a neighborhood merely because its original/reference Pfaffian is small: the susceptibility insertion exactly undoes its suppression in this channel.

For any actual positive background law \(w\) in a sector where this model exactly factors, absorb a common positive spectator factor into \(w\). Then
\[
 \frac{\int T L_{\rm miss}\,dw}{\int T\,dw}
 =\frac{2\tau}{1+\tau}\,
 \frac{\int(1+x^2)^{-1}\,dw}{\int x^2(1+x^2)^{-1}\,dw}.
\]
The \(O(V)\) gate for that sector is exactly an averaged scalar second-moment lower bound of order \(\tau/V\sim N^{-5}\) in this unchanged spectator law. No pointwise gap \(|x|\gtrsim N^{-5/2}\) is required: a sufficiently large second moment suffices with arbitrarily small occupied \(x\). If the spectator-weighted law concentrates below that scale, the target can fail in this model despite a regular positive reference on every sampled field. This gives a concrete route for a genuine native quartet: prove a positive conditional second moment of the spectral coordinate (or a corresponding transverse perturbation of the full compressed matrix), preserving correlated outside eigenmodes and the complete contact. In the interacting gauge law neither exact factorization nor any suitable conditional second moment is assumed.

This pertains only to the positive terminal susceptibility diagnostic; it is not a model of the signed actual Ward row or a substitute for the source/history.
