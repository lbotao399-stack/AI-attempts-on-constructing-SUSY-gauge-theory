# Robust relative calibration of the massive holdout

This is an optional intermediate test for draft #298, not a change of the massless SYM target or the scoring ledger. Use its two full gluino–glue calibration rows, keep the electric row out of the fit, and use the original signed normalization. Convert the independently prescribed positive physical mass to the lattice fitting convention before forming \(r=s+\mu_* c\). This is a separated Ward test; contacts remain independent.

## Exact projection and error transfer

For two real rows, set \(\delta=\det(c,\tau)\ne0\) and solve \(c x+\tau y=-r\), \(x=\mu_{\rm fit}-\mu_*\) (with \(y\) defined by this sign convention). With \(Q=I-\tau\tau^T/\|\tau\|^2\), \(|x|=\|Qr\|/\|Qc\|\). The held-out residual is
\[
H=r_3-[c_3,\tau_3][c,\tau]^{-1}r.
\]
Equivalently, subtract only the fitted mixing contribution at prescribed mass to form \(\bar r_3=r_3-\tau_3\tau^Tr/\|\tau\|^2\) and similarly \(\bar c_3\); then \(H=\bar r_3+x\bar c_3\). This only requires relative control of the projected physical mass column. With fixed rows and an ellipsoid of allowed residual errors \(\Delta=(\Delta r_1,\Delta r_2,\Delta r_3)=Bz,\ \|z\|\le1\), the exact worst held-out error is \(\|B^T(-[c_3,\tau_3][c,\tau]^{-1},1)^T\|\). Retaining correlations may help substantially: any residual error in the span of the complete columns \((c,c_3)\), \((\tau,\tau_3)\) disappears from the holdout; a mass-column error still shifts the calibrated mass and must be checked separately.

## When even the fit columns are approximate

Fix a real reference calibration matrix \(M_0\), invertible, on the same row units and physical conventions. Suppose \(M=[c,\tau]=M_0+\Delta M\), \(E=M_0^{-1}\Delta M\), and \(\|E\|\le\eta<1\). Let \(q=M_0^{-1}r\), \(a=[c_3,\tau_3]\) (the actual held-out row). Then \(M^{-1}r=(I+E)^{-1}q\), so
\[
\|(I+E)^{-1}q-q\|\le \frac{\eta}{1-\eta}\|q\|.
\]
Therefore
\[
\begin{split}
|x+q_1| &\le \eta(1-\eta)^{-1}\|q\|,\\
|H-(r_3-a_0 q)| &\le
(\|a-a_0\|+\|a\|\eta(1-\eta)^{-1})\,\|q\|
\end{split}
\]
for any reference held-out row \(a_0\). If mass and mixing coordinates require different units, apply a fixed declared diagonal column rescaling and convert the extracted mass component back at the end. Row units and source conventions must be fixed before looking at row 3. The hypotheses are normalized operator estimates, not estimates of the raw determinant; a common vanishing amplitude is harmless if it cancels in \(E,q\) while row 3 is retained in its actual physical units. The lower bound needed here is genuine control of *both* calibration directions relative to their errors. Choosing \(M_0\) from an unrelated positive comparator would require a same-history comparison.

## Remaining native requirements

A fit is not a trajectory. The strict-subpole result on the compatible cutoff grids rules out using that regime for the specified nonzero separated odd witness, also at a positive target mass; it does not rule out all trajectories. The QCD mass-ray pressure conclusion is at a selected point and cannot be inserted at this independently calibrated point without a uniform or local relative transport bound. Use the marked shell estimate and separately the native thermal-weighted odd overlap on a common trajectory. No X2/X3 closure or score increase.
