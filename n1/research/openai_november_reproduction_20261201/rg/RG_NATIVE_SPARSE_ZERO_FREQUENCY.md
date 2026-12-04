# A sparse, relative native-clock certificate for zero-frequency covariance

Use the centered, real symmetrized Gram \(K_r\) on selfadjoint original AP physical slice operators, as in RG_NATIVE_ZERO_FREQUENCY_MIDPOINT.md. For a mass–spatial plaquette pair the physical mixed Gram agrees with the native signed derivative at every integer lag, including zero (only one mark is Grassmann), as in RG_NATIVE_MATSUBARA_COVARIANCE.md. For the diagonal mass Gram at coincidence keep its operator product, including the original coherent contact, rather than inserting a literal square of the Grassmann source. The matrix Gram is positive-measure weighted with lag kernel \(k_r(q)=(q^r+q^{N-r})/(1+q^N)\), \(q\in[0,1]\).

Write \(n=\lfloor N/2\rfloor\), \(R_r=K_r-K_n\) for \(0\le r\le n\), and \(D=S_0-NK_n\), where \(S_0=\sum_{r=0}^{N-1}K_r\). The original kernel is decreasing and convex in the integer lag on this half interval: \(R_r\succeq R_{r+1}\succeq0\) and \(\Delta^2R_i=R_{i-1}-2R_i+R_{i+1}\succeq0\). This covers atoms at \(q=0,1\) by continuity. For either parity,
\[
 D=\sum_{r=0}^{n-1}(R_r+R_{r+1}),\qquad R_n=0.
\]
Thus the desired long susceptibility is exactly the unit-step trapezoid of a positive convex sequence after subtracting its original midpoint.

Partition the integer half-clock \([0,n]\) into successive intervals \([a,b]\) with \(b=\min(n,a+\max(1,\lfloor\delta(a+1)\rfloor))\) for \(0<\delta\le1\), starting at \(a=0\). Measure only these endpoints and form the coarse trapezoid
\[
 U=\sum_{[a,b]}(b-a)(R_a+R_b).
\]
On every interval, exact summation by parts gives
\[
 (b-a)(R_a+R_b)-\sum_{r=a}^{b-1}(R_r+R_{r+1})
 =\sum_{i=a+1}^{b-1}(i-a)(b-i)\Delta^2R_i .
\]
Unit intervals have zero error. Every other interval has \(d=b-a\le\delta(a+1)\), so each coefficient is at most \(\delta^2 i^2/4\). The full second-difference budget is
\[
 \sum_{i=1}^{n-1}i^2\Delta^2R_i
 =D-n^2R_{n-1}\preceq D.
\]
Consequently for \(\varepsilon=\delta^2/4\),
\[
 U/(1+\varepsilon)\ \preceq\ S_0-NK_n\ \preceq U .
\]
There are \(O(\delta^{-1}(1+\log N))=O(\varepsilon^{-1/2}(1+\log N))\) endpoints: the initial unit steps take at most \(O(\delta^{-1})\), after which \(a+1\) grows by a factor at least \(1+\delta/2\) on each non-last step. The estimate is relative to the nonstatic matrix response \(D\), not to \(K_0\) or the unknown partition. It avoids a full native first Matsubara scan, and uses only unshifted integer physical cut values, the same mass, state and operator representative.

For uncertain inequalities on the measured \(K_r\), no large midpoint subtraction enters the final total-operator enclosure. Define \(T_{\rm coarse}=\sum d(K_a+K_b)\), with the same endpoint weights; then \(U=T_{\rm coarse}-2nK_n\), so
\[
 \frac{T_{\rm coarse}+((1+\varepsilon)N-2n)K_n}{1+\varepsilon}
 \ \preceq\ S_0\ \preceq\
 T_{\rm coarse}+(N-2n)K_n .
\]
All coefficients are nonnegative. Propagate actual interval widths for the endpoint readings separately from this analytic error. With exact input, the difference between the two matrices is \(W=\varepsilon U/(1+\varepsilon)\); the error of the mixed \(M,B\) zero-mode entry relative to the lower enclosure has absolute value at most \(\sqrt{W_{MM}W_{BB}}\) by positivity of the ordered remainder. If geometric quadrature costs less than direct Matsubara measurement, take this enclosure, and intersect it with \(0\preceq S_0-NK_n\preceq2S_1\) when the first response is also available.

This provides a measurement schedule for any chosen physical smeared test whose individual clocks can be certified. It does not assume endpoint measurements, spatial summability, or a uniform interacting mass/current estimate. For the original signed-good chart comparison on mass–plaquette, endpoint mixed cofactor errors remain exponentially small in \(\beta^2\) with this weighted sum (total weights are \(O(N)\)). It supplies no sign or score by itself. The exact BigInt replay passed 36,720 identities/inequalities over both period parities, including the extreme gaps.
