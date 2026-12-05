# Pointwise overlap partition normalization from both existing high traces

In the same positive adjoint overlap reference as OVERLAP_FIXED_GRADE_LOW_MODE_TAIL, keep the low squared ratio \(\ell\) exactly and write \(d=b^2-m^2\), \(v_i=(1-r_i)/x_i(m)\) on the high list, \(A=\sum v_i=T_m\), \(B=\sum v_i/(1+dv_i)=T_b\). If \(d=0\) or \(A=0\) the high factor is one. Otherwise \(s_i=(1+dv_i)^{-1}\) and weights \(v_i/A\) have mean \(u=B/A\). For the high log cost \(J=\sum_i\log(1+dv_i)\),
\[
 J=dA E[\psi(s)],\qquad \psi(s)=\int_0^1\frac{s}{t+(1-t)s}\,dt=-\frac{s\log s}{1-s}.
\]
The integrand is increasing concave, so \(J\le dA\psi(u)\). This dominates the older AM–GM cap \(h\log(1+d A/h)\) because concavity in \(v\) of \(v/(1+dv)\) gives \(u\le (1+dA/h)^{-1}\). Use the pointwise unsquared lower \(\sqrt\ell e^{-dA\psi(u)/2}\), keep the maximum with the original Bonferroni branch, and average only afterward in the original positive reference. No independent sampling histories are substituted for the two traces.

An optional third trace \(C=\sum_i v_i/(1+dv_i)^2\), available without another solve if the same spectral list is already computed, gives the explicit refinement
\[
 J\le dA\left(\psi(B/A)-\tfrac16[C/A-(B/A)^2]\right).
\]
Indeed \(f_t''(s)=-2t(1-t)/(t+(1-t)s)^3\le-2t(1-t)\) on \(0<s\le1\). Apply the strong Jensen bound pointwise and integrate. If only directed intervals are known, subtract a certified *lower* variance, or zero, from an upper bound. For the two-trace cap with measured intervals use the monotone perspective \(A\psi(B/A)\): it is increasing in each argument on \(0<B\le A\) (concavity and \(\psi(0)=0\) give \(\psi-u\psi'\ge0\)). Thus evaluate at \(A_+\) and \(\min(A_+,B_+)\); handle an empty high list separately. This avoids an interval division by a lower trace that may vanish. The exact rational companion checks 4,650 pointwise identities/bounds on 150 systems before integration. Actual interacting trace or probability inputs remain required; no score credit.
