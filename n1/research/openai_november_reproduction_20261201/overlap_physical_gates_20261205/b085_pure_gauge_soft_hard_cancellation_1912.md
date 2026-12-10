# B08.5: a positive soft Schur return is automatic for a pure-gauge tilt across a gap

This is a calibration identity for the actual overlap, not a replacement target for its physical pressure. At an invertible admitted field, let \(A\) be the actual Hermitian adjoint overlap and let \(P,Q\) be its reducing soft and hard spectral projections. Write \(B=PAP\), \(D=QAQ\) on their ranges. Apply a periodic lattice gauge transformation with actual anti-Hermitian adjoint generator \(K\). Gauge covariance (including the AP seam with a periodic gauge transform) gives \(A(s)=e^{sK}Ae^{-sK}\). Keep the original \(P,Q\) fixed as in the untracked Schur calculation. Put \(X=QKP\), so \(PKQ=-X^*\).

The first derivative is \(V=[K,A]\), and the second Taylor coefficient is \(W=[K,[K,A]]/2\). Let \(K_P=PKP\). The exact block calculation gives
\[
 V_{QP}=XB-DX,\quad
 W_{PP}=\tfrac12[K_P,[K_P,B]]+
          X^*DX-\tfrac12\{B,X^*X\}.
\]
Hence the second Taylor term of the fixed-\(P\) Schur complement is
\[
 S_2=\tfrac12[K_P,[K_P,B]]+
            \tfrac12\{B,X^*X\}-B X^*D^{-1}X B .
\]
Indeed expand \(V_{PQ}D^{-1}V_{QP}\); the whole \(X^*DX\) term cancels. These are actual signed blocks, with no frozen eigenvalue substitution. Both blocks stay invertible for a sufficiently small real interval at finite cutoff.

In \(\log|\det S(s)|\), the internal commutator contributions cancel against the first-derivative-square term (they are the Taylor coefficients of conjugating \(B\) within its own range). The coefficient of \(s^2\) is therefore
\[
 \|X\|_{\mathrm{HS}}^2-\operatorname{Tr}(B X^*D^{-1}X).
\]
In particular it is at least \((1-u/v)\|X\|_{\mathrm{HS}}^2\) if \(\|B\|\le u<v\) and \(|D|\ge v\). Thus a perfectly pure-gauge variation can show a strictly positive soft determinant slope whenever it mixes across the cutoff. Directly, \(\log|\det(QA(s)Q)|\) has the opposite coefficient \(\operatorname{Tr}(B X^*D^{-1}X)-\|X\|_{\mathrm{HS}}^2\). The full determinant is exactly constant; the same conclusion holds for any consistently normalized positive Pfaffian power. Transporting the actual projection with the gauge removes this artifact at the outset. For a covariant marked observable, the source and its physical contact terms must transform too; frozen sources are not a gauge-invariance test.

Practical audit: feed an actual periodic pure-gauge direction through the *whole* signed and marked response, and check exact soft/hard cancellation before attributing any positive sideband slope to native pressure. A non-pure-gauge compact pulse still needs its actual field-strength variation, matched hard factor and original-source response. This identity neither rules out that pulse mechanism nor closes any score gate.
