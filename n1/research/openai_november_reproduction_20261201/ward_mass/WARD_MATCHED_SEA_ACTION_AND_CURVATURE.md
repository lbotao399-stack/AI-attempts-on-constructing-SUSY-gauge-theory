# Native long-clock Ward action and transport curvature

Write a native ordinary even conjoined clock with fixed padding \(p\) as \(\|B^{(N-k-p)/2}YB^{(k-p)/2}\|^2_{\mathrm{HS}}/(N^3Z_N)\), with \(Y\) the complete padded source. At admissible shifts \(t\pm1\), use \(M_Y=B^{(N-t-p-1)/2}YB^{(t-p-1)/2}/\sqrt{N^3Z_N}\). Then exactly
\[
C_Y(t-1)-C_Y(t+1)=\|BM_Y\|^2-\|M_YB\|^2
=\operatorname{Tr}[(b^2I-B^2)(M_Y^\dagger M_Y-M_YM_Y^\dagger)]
\]
for \(b\ge\|B\|\), on the original positive transfer realization. The difference of this action imbalance for the two [original conjoined marks](WARD_CONJOINED_REFLECTED_MARKS.md) equals \(-4P/Z_N^2\). Thus the native nonlocal supplier measures incoming versus outgoing action at one extra step **after** both original slabs propagate the complete mark. It is not determined by one-window plaquette data.

If a verified one-step factorization \(B/b=K_r\cdots K_1\) uses contractions, the left action deficit decomposes exactly as a sum of positive substep losses
\(\|M\|^2-\|(B/b)M\|^2=\sum_j\|(I-K_j^\dagger K_j)^{1/2}K_{j-1}\cdots K_1M\|^2\).
The right counterpart reverses the order and uses \(K_jK_j^\dagger\). All spatial and fermionic factors stay; isolating a gauge convolution substep gives no comparison for the other losses.

A second direct native read uses \(K_{XY}(k)=\operatorname{Tr}(B^k X B^{N-k}Y^\dagger)/Z_N\) in a positive AP realization, with \(X,Y\) the complete ordered paired marks. For \(C_X=[B,X]\), \(C_Y=[B,Y]\), exact expansion gives
\[
 \operatorname{Tr}(B^k C_X B^{N-1-k}Y^\dagger)/Z_N=K_{XY}(k+1)-K_{XY}(k),
\]
\[
 \operatorname{Tr}(B^k C_X B^{N-2-k} C_Y^\dagger)/Z_N
=K_{XY}(k+2)-2K_{XY}(k+1)+K_{XY}(k).
\]
The diagonal second read is a positive Hilbert–Schmidt Gram with both original arcs. At period 48 the complementary triplets are \(15,16,17\) and \(31,32,33\). Cross terms by polarization retain each actual projector and source contact; for a Hilbert-space projector \(P\), the required transport insertion is \([B,PX]=P[B,X]+[B,P]X\). Extra density or cubic terms remain additive complete marks when not represented by this commutator. No native signed inequality between these readings is asserted.
