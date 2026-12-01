# Where the high-transfer-gap part of the original Ward mass slope can remain

Use the same physical signed AP transfer \(X>0\), \(Z=\operatorname{Tr}X^N\), \(t=N/3\), original complete source marks, and original one-slot connected scalar insertion \(H=\widehat H-h_0I\), with \(\|H\|\le CV_s\). Keep both thermal arcs and only split the exact unmarked-slot derivative at the fixed base mass. No projection is differentiated. This complements CURRENT_CONDITIONAL_MASS_SLOPE; it does not certify a positive slope.

## A. Actual high-source tails at interior slots

Rotate a disjoint unmarked scalar insertion to read
\[
 {\cal I}_{A,B}(a,b,c)=Z^{-1}\operatorname{Tr}[H X^a A X^b B^\dagger X^c],
 \quad a+b+c=N .
\]
The exact original grouped width corrections contribute bounded shifts to the exponents. Define
\[
 {\cal G}_A(v)=Z^{-1}\|X^{v/2} A X^{(N-v)/2}\|_2^2,\qquad
 \xi_{ij}=\log(\lambda_i/\lambda_j).
\]
At points where \(2a,2c\in[0,N]\), cyclicity and physical Hilbert--Schmidt Cauchy--Schwarz give
\[
 |{\cal I}_{A,B}(a,b,c)|\le \|H\|\,\sqrt{{\cal G}_A(2a){\cal G}_B(2c)}.
 \tag{1}
\]
In fact take factors \(X^a A X^{N/2-a}\) and \(X^c B X^{N/2-c}\); their join preserves the exact power \(b\). For \(2a,2c\in[2s,N-2s]\), a mark on \(|\xi|>\Lambda\) gains \(e^{-s\Lambda/2}\) in (1) compared with the square root of the sum of its true source squares at the earlier and later lags \(2a\pm s\), respectively \(2c\pm s\). The squared-weight ratio is \(e^{(v-v')\xi}\); set \(v'=v+s\) for \(\xi>0\) and \(v'=v-s\) otherwise. For the centered clock factor \(\sinh \xi\), consume at most two units of \(s\) in the squared exponential; for the low part the multiplying factor is bounded by \(\sinh\Lambda\). This is valid for complete unbounded relative electric forms by positive finite spectral approximation and the established full-mark thermal squares at the comparison lags. The actual source width must be smaller than \(s\).

Set \(s=\eta N\), with \(\eta>0\) fixed and sufficiently small, and \(\Lambda=M\log N/N\). At these slots, terms with a high external source are smaller than any prescribed inverse power by choosing \(M\) large enough; the total number of slots, \(\|H\|\), and the true reflected norms at comparison lags have polynomial upper bounds. On the short scalar arc this removes all but an \(O(\eta N)\) neighborhood of each of its ends. On the long scalar arc it pays the central interval \(a,c\in[s,N/2-s]\), but not the boundary interval of order \(N\). Both arcs use the same original \(Z\).

## B. Original normalization if only the scalar's transfer gap is filtered

Let \(H_\ell=f(N\operatorname{ad}_{\log X}/L)H\) at the fixed base, where \(f\) is smooth, equal to one on \([-1,1]\), and vanishes outside \([-2,2]\). The original \(H\) is recovered by adding \(H-H_\ell\). Without reweighting any gauge history, move the clock using the scalar instead of the sources. Set \(r=(a+c)/2\). Then
\[
 {\cal I}_{A,B}(a,b,c;H_\ell)
 =Z^{-1}\operatorname{Tr}[\widetilde H_\ell X^r A X^b B^\dagger X^r],
 \qquad
 \widetilde H_\ell=X^{(c-a)/2}H_\ell X^{(a-c)/2}.
 \tag{2}
\]
The shifted scalar operator is defined by Fourier functional calculus of the relative transfer gap. Its norm is at most \(\|H\|\,\|\widehat {e^{v y}f(y)}\|_1\) with \(|v|\le L/2\) (normalized Fourier convention). Integration by parts yields \(C_f(1+L)^2e^L\|H\|\); no individual transfer inverse acts on a general vector. In (2), both current factors have the original reflected norm at the single physical lag \(a+c\), irrespective of the position of the scalar insertion. The earlier/later true-lag estimates now apply to a high mark at **every** disjoint unmarked slot on either arc, including near its ends. The centered difference costs fixed integer offsets as above. If \(L=K\log N\) for fixed \(K\), the modular norm loses only a polynomial, and choosing \(M\) after \(K\) makes the original full-mark high-source tail within this scalar component smaller than any desired inverse power.

There is an exact support constraint. In a trace around the spectral triangle, write scalar gap \(\xi_H=\log(\lambda_i/\lambda_j)\) and the two marked same-orientation gaps \(\xi_A=\log(\lambda_j/\lambda_k)\), \(\xi_B=\log(\lambda_i/\lambda_k)\). Then \(\xi_B-\xi_A=\xi_H\). A marked gap greater than \(\Lambda\) in magnitude thus forces the other marked gap to have magnitude greater than \(\Lambda-2L/N\) in the filtered scalar component. Conversely scalar entries with \(|\xi_H|>2\Lambda\) have zero pairing against two marks both supported on \(|\xi|\le\Lambda\). This uses relative gaps, not a restriction of individual energies or a modified partition.

Together (1) and (2) isolate the not-yet-controlled high-source derivative to the high scalar-transfer-gap component on the late/early clock-boundary slots, separately from genuinely overlapping/contact slots. At a true numerator root apply the split in the exact frozen zero-mean residual and then contract against the independent (unmodified) \(d\)-history. Nothing here bounds the sign of the remaining term, divides the superpolynomial bounds by an unknown Wronskian, finds an actual current floor, or changes the score. All roots and endpoints still refer to the original unsplit numerator and determinant.

The already proved complete-source upper via the arithmetic/geometric thermal inequality is uniform in all admitted disjoint lags, not only a fixed macroscopic strip. Consequently one can take \(s=\lfloor N/(\log N)^r\rfloor\) and \(\Lambda=M(\log N)^{1+r}/N\) for any fixed \(r>0\). With \(M\) chosen for the desired inverse power, all but \(o(N)\) short-arc slots are paid. Approximately one third of a whole period on the long arc is still exceptional. This shrinking buffer concerns an absolute high-band derivative estimate; it does not claim the current-conditioned multiplicative bound at this wider source cutoff without paying its modular constants separately.
