# Exact finite thermal-gap cone for archived or native Ward clocks

Use the original full-source thermal Wronskian at period 36 and the identical signed-vacuum normalization at every clock. The physical positive-gap representation in [the archived panel exclusion](../majorana_elimination/ward_scalar_clock_orbits.md#full-source-wronskian-at-the-fixed-negative-mass) is \(W(18-\ell)=\int_{v>0}\sinh(\ell v)\,d\lambda(v)\), all common positive constants absorbed in the gap measure. The following is a finite feasibility test for that **necessary scalar** channel. It is not a characterization of the full transfer representation with its physical sources.

For \(\ell=1,\ldots,11\) define \(w_{\ell-1}=W(18-\ell)\), and put \(t=\cosh v-1\). Since \(\sinh(\ell v)/\sinh v=U_{\ell-1}(1+t)\) for the Chebyshev polynomial of the second kind,
\[
 w_k=\sum_{r=0}^k B_{kr}s_r,\qquad
 U_k(1+t)=\sum_{r=0}^k B_{kr}t^r,\qquad
 s_r=\int t^r\,d\nu(t),
\]
where \(\nu\) is the push-forward of \(\sinh v\,d\lambda(v)\). The leading coefficient is \(2^k\), so the clock-to-moment transform is rational triangular. It uses the actual \(W\), not a guessed measure for one sign of a Euclidean clock or independent line weights. It absorbs no sample-dependent norm. A positive vacuum is still checked separately.

## Finite certificates, and exact strict-interior converse

For even moment degree \(2d\) (here \(d=5\)) define the Hankel and shifted Hankel
\[
 H_d=(s_{i+j})_{0\le i,j\le d},\qquad J_{d-1}=(s_{i+j+1})_{0\le i,j<d}.
\]
They must be positive semidefinite by integrating \(p(t)^2\) and \(t q(t)^2\) against the physical measure. A rational negative quadratic direction is a supported **linear clock certificate** after applying the triangular transform. Sum several such directions with nonnegative coefficients and normalize in clock coordinates if needed; apply their fixed contrast to interval endpoints outward. This tests the original Wronskian scale, not the norm of a rescaled matrix chosen per field. If rejecting every member of a convex archival panel, use the same witness on every member simultaneously. Semidefinite fitting is a search tool; exact replay should verify the rounded separating coefficients against the actual original clock intervals.

Conversely if \(H_d\succ0\) and \(J_{d-1}\succ0\), this finite clock vector has an exact positive-gap representation on **at most \(d+1\) positive nodes**, whether or not it comes from a physical gauge ensemble. Choose the one missing \(s_{2d+1}\) large enough that \(J_d=(s_{i+j+1})_{0\le i,j\le d}\succ0\), by its one-block Schur complement. On the polynomials of degree at most \(d\) with inner product \(H_d\), define the positive self-adjoint operator \(T\) through \(\langle p,Tq\rangle=p^T J_d q\). For \(\deg q<d\), \(Tq=tq\) exactly by equality of each tested coefficient inner product. Thus \(T^k1=t^k\) for \(k\le d\), and \(\langle T^i1,T^j1\rangle=s_{i+j}\) reconstructs all the supplied moments. The spectral theorem gives atoms \(\|E_T(\{t\})1\|^2\) at \(t>0\). Dividing them by \(\sinh(\operatorname{arcosh}(1+t))\) reconstructs a finite positive gap representation for \(W\). In the singular case the two PSD tests alone do not imply representability: for degree two, \(s=(1,0,1)\) passes but positivity of \(t\) forces a measure with \(s_1=0\) to sit at \(t=0\), contradicting \(s_2=1\). It is not legitimate to certify actual compatibility solely by numerically near-PSD eigenvalues.

## Consequence for replacement of an excluded panel

If a unit-\(\ell^1\) clock contrast \(c\) is thermal nonnegative and all accepted archived pair vectors (in the same raw units) obey \(c^Ty\le-\gamma\), any true weighted decomposition \((1-\eta)y+\eta z\) with \(y\) in that *specific* convex panel satisfies \(c^Tz\ge\gamma(1-\eta)/\eta\). A finite independent upper bound \(c^Tz\le M\) therefore requires \(\eta\ge\gamma/(M+\gamma)\); if no bound on the missing chart complement exists this is not a lower probability bound. Analogously an arbitrary additive correction in uniform raw clock units must have norm at least \(\gamma\). Do not infer an error in a particular clock from the absence of a true measure on this panel. Use the archive exclusion and the separate measured current uncertainties to motivate new native histories, not to assign the integrated endpoint sign.

The 3,170 exact replay checks cover polynomial inversion, Hankel positivity on finite positive support, vulnerable singular data and the physical clock order. It does not load or reclassify an archive or prove an unrestricted sign.
