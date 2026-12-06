# Independent temporal rates for a reduced physical Wilson dictionary, and the duplication obstruction

Use the original normalized same four-space limit and even positive matrix spectral measure ν for the finite family of bounded time-zero spatial Wilson words in merged #402. Let \(G_0=\int \rho_\lambda(\omega)d\nu(\omega)\), \(\rho_\lambda=\lambda^2/(\lambda^2+\omega^2)\), \(\lambda>0\). First choose any dictionary basis modulo the common null space of ν, equivalently of \(G_0\). If this reduced space is nonempty its minimum eigenvalue is \(\gamma>0\). The theorem below gives one independently variable positive-time smearing per member of that reduced basis. It is not a statement about preserving an overcomplete family after assigning different profiles to dependent words.

Assign distinct decay rates \(\lambda_i>0\), write \(H_i(\omega)=(1-i\omega/\lambda_i)^{-1/2}\) with the branch \(H_i(0)=1\), and use positive-time Gamma profiles \(h_i(t)=\sqrt{\lambda_i/(\pi t)}e^{-\lambda_i t}\). The cross form is
\[
 K_{ij}=\int \operatorname{Re}(H_iH_j)\,d\nu_{ij}.
\]
Indeed the finite-cutoff positive-time cross multiplier is the real part of the product of the two one-sided transforms times the one-slice reflection phase. Reflection evenness of each cross measure follows by polarization on the single time-zero even dictionary. The two finite-cutoff binomial-smearing tails go to zero separately as aN→∞; the two profiles converge separately in L¹, so the cross coefficients converge in the same physical hierarchy, using the uniform bound on word correlations and the compact approximations from #402. Equivalently, for the infinite lattice-binomial transforms the cross multiplier is bounded by \(C(1+|\omega|)^{-1}\) uniformly in a at fixed rates by \(|1-e^{-\lambda_i a+ik}|\gtrsim a(\lambda_i+|\omega|)\), \(\omega=k/a\), \(|k|\le\pi\). It hence tests the same spectral weak limit, without requiring tightness of mass escaping to infinity.

For \(\omega\ne0\), set \(z_i=\arctan(\lambda_i/|\omega|)\). Then
\[
 \operatorname{Re}(H_iH_j)
 =\frac{\sqrt{\lambda_i\lambda_j}}
 {[(\lambda_i^2+\omega^2)(\lambda_j^2+\omega^2)]^{1/4}}
 \sin[(z_i+z_j)/2].
\]
As rates vary the sum of nonnegative log-rate derivatives of the log of this expression is at most 2: the prefactor contributes ≤1, and for \(z=(z_i+z_j)/2\), \(\sum_i\partial_{\log\lambda_i}z\le z\) and \(z\cot z\le1\). Here the two legs are differentiated independently even if indices coincide. Thus if every \(|\log(\lambda_i/\lambda)|\le\delta\), the absolute rank-entry multiplier difference is at most \((e^{2\delta}-1)\rho_\lambda\), also at ω=0 by continuity. Positivity of the matrix measure gives \(\int\rho_\lambda\,d|\nu_{ij}|\le\sqrt{(G_0)_{ii}(G_0)_{jj}}\). For complex coefficient vectors Cauchy–Schwarz therefore gives
\[
 \|K-G_0\|\le (e^{2\delta}-1)\operatorname{tr}G_0.
\]
Any \(\delta\) with the RHS \(<\gamma\) gives a strictly positive Gram for independently chosen decay rates (and strictness allows replacing each \(h_i\) by an independently selected real smooth compact positive-time profile sufficiently close in L¹). This is cutoff-limit positivity on the retained normalized physical dictionary; positive neighbourhood size is dictionary-dependent.

There is a sharp limitation to assigning *many* rates per word from these inputs alone. For any two transforms \(H_i=A_i+iB_i\), the real pointwise cross matrix is \(A A^\top-BB^\top\). On one frequency it has determinant \(- (A_1B_2-A_2B_1)^2\) for two profiles, strictly negative at any nonzero frequency if the rates differ (their phases differ). A positive translation spectral measure concentrated at the pair \(\{\pm\omega_0\}\) for one time-reflection-even word gives this exact negative matrix when that same word is duplicated with the two rates. This abstract stationary counterexample is realizable on a uniform phase circle: pick \(A(\theta)=\cos\theta\), translate \(\theta\mapsto\theta+\omega_0 t\), reflect \(\theta\mapsto-\theta\). It is not a counterexample to the actual gauge theory. Its relevance is to separate positivity on an independently perturbed finite dictionary from positivity on the full span of time histories; the latter requires actual dynamics beyond stationarity and evenness.

A route which would work at the level of measures is to use transforms \(p_i(\omega^2)H_\lambda(\omega)\) for real polynomials \(p_i\); their pair multiplier is \(\rho_\lambda p_i p_j\), a positive diagonal congruence of the physical spectral matrix at every ω. But these are derivatives of the singular base profile, not admissible L¹ time probes. A rigorous realization by true positive-time test sequences would need integrable physical spectral moments and derivative approximation in the original hierarchy. This conditional observation gives no such moments and does not close full B02.
