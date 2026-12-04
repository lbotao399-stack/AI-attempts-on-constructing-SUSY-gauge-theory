# Pilot-pivoted native Ward determinant and an exterior confidence certificate

The heavy native marks are the six **undivided oriented** readings \((\tau_+,\tau_-,s_+,s_-,c_+,c_-)\), with exact conditional center averaging (including the periodic strip seam and crossing terms). Draw the retained exterior under its true marginal. For example, under a positive normalized pure-Wilson law, the original Pfaffian/cofactor sign and any actual extra likelihood are in the mark, not in the probability of a hidden signed draw. The canonical \(P,\widehat\delta\) are constructed from means. No per-history signed vacuum division is made. A separately measured nonzero physical vacuum affects normalization through a common positive square only. What follows is valid for independently sampled actual exterior histories; a locally invariant conditional update alone does not certify stationary independent draws or mixing.

## Watch the small contrast rather than four large products

Use \(D=P/2\) with raw matrix
\[
 X_P=\begin{pmatrix}\tau_-&\tau_+\\s_-&s_+\end{pmatrix}
\]
and \(\widehat\delta=-2D\) with
\[
 X_\delta=\begin{pmatrix}\tau_-&\tau_+\\-c_-&c_+\end{pmatrix}.
\]
In both cases \(D=\det(\mathbb E X)\); half factors and orientations come from the original ordered identities. If useful permute rows/columns so the largest pilot entry is top left, recording the parity of permutations. With any fixed real \(u,v\), take raw linear combinations per history:
\[
 A=X_{11},\quad B=X_{12}-vX_{11},\quad
 C=X_{21}-uX_{11},\quad Q=X_{22}-uX_{12}-vX_{21}+uvX_{11}.
\]
Then \(D=\mu_A\mu_Q-\mu_B\mu_C\) exactly, since the operation consists of unit row/column shears on the raw matrix. Use an **independent pilot** to set \(u=\hat X_{21}/\hat X_{11}\), \(v=\hat X_{12}/\hat X_{11}\), provided the pivot is sufficiently large. With a bad pivot choose bounded \(u,v\) arbitrarily including zero; exactness does not require convergence of the pilot. This computes a signed residual along the actual propagated rows, not a proxy current normalization. Shears commute with exact center conditional expectation, so evaluate each contracted center variance by applying the real shear vector on both sides of the covariance, keeping mixed source terms. Never subtract standard deviations instead. The original one-history contrast covariance enters without forming an ill-conditioned difference of independently normalized means.

One can use the exact independent-history estimator of this determinant:
\[
 \widehat D_U=\frac{(\sum_i A_i)(\sum_i Q_i)-\sum_i A_i Q_i
                 -(\sum_i B_i)(\sum_i C_i)+\sum_i B_i C_i}
                {n(n-1)} .
\]
Homogeneous coefficients are fixed conditional on the pilot. This is the original ordered U-statistic algebraically, sample by sample: replacing each \(X_i\) by the sheared \(X_i\) leaves the polarized determinant unchanged for each pair. This observation is also a limitation: the shear **does not improve the exact U-statistic variance by itself**. It improves the *sign certificate and interval arithmetic* when \(B,C,Q\) are small or low variance, and provides inexpensive independent diagnostics on that same scale. Actual reduction of the estimator variance requires genuine center conditioning, other control variates, or more exterior draws.

## Certified setup with independent calibration and evaluation

For each of the four transformed scalar readings assume a **proved** deterministic support interval of width \(L_j\) under its actual exterior draw (not empirically observed max or a frozen-flat bound). Use the raw \(Z_j\) after conditional center averaging. Pair \(2m\) additional independent calibration histories. For the j-th component let \(W_{j,k}=(Z_{j,2k}-Z_{j,2k-1})^2/2\). It is nonnegative and at most \(L_j^2/2\), and \(\mathbb E W_{j,k}=\operatorname{Var} Z_j\). Conditional on the pilot, Hoeffding gives jointly, except probability \(4\eta\),
\[
 V_j=\min\left\{L_j^2/4,\;\frac1m\sum_k W_{j,k}
          +\frac{L_j^2}{2}\sqrt{\frac{\log(1/\eta)}{2m}}\right\}
 \ \ge\ \operatorname{Var}Z_j .
\]
The \(L_j^2/4\) cap follows from the midpoint of the actual support interval. Sharing a calibration history across the four components is allowed; use the union bound, not component independence. Support proofs can certify a narrow clipped interval only if the clipping bias is separately proved on the actual ensemble: if \(\mathbb E|Z_j-\mathrm{clip}(Z_j)|\le \epsilon_j\), run this step on the clipped contrast and add \(\epsilon_j\) to its evaluation radius. Without that proof clipping does not certify the physical sign.

On a third independent \(n\)-history batch, apply scalar Bernstein for every component with \(t=\log(8/\alpha)\). Simultaneous means satisfy, except probability at most \(4\eta+\alpha\),
\[
 |\mu_j-\bar Z_j|\le e_j
   =\sqrt{\frac{2V_jt}{n}}+\frac{2L_jt}{3n}.
\]
Use exact interval or rigorous upward elementary functions in an implementation. If independent exact stationary draws cannot be certified, this guarantee applies only after controlling their *joint* law distance to the claimed sampling law. For instance, if ordered conditional TV errors are uniformly at most \(\varepsilon_i\) for each released sample including the pilot, sequential coupling gives at most \(\sum_i\varepsilon_i\) additional failure. Local acceptance rates and autocorrelation traces alone do not certify this sum. Numerical enclosure errors of the native directed mark must also be retained in both differences and mean intervals.

From these four radii the exact interval sign reader is obtained by ordinary interval multiplication on \(\mu_A\mu_Q-\mu_B\mu_C\), or by the single easily budgeted sufficient bound
\[
 |D-(\bar A\bar Q-\bar B\bar C)|
 \le |\bar A|e_Q+|\bar Q|e_A+e_Ae_Q
     +|\bar B|e_C+|\bar C|e_B+e_Be_C.
\]
The plug-in center used here need not be unbiased; the rectangle proof certifies the true independent-history determinant. The separate \(U\) above is the unbiased point estimator when desired. If the center interval contains zero, do not report a protected sign or silently use a small plug-in standard error. Pilot selection and error allocation among the two determinants is fixed or adjusted on independent data; choose joint failure probabilities by a union bound.

For a controlled rank-one-near example let \(X=\left(\begin{smallmatrix}1&1+b\\1+c&1+b+c+q\end{smallmatrix}\right)\), \(|b|,|c|\le h\), \(q=h^2Y\) with \(|Y|\le 1\). The pivot \(u=v=1\) converts supports to \(0,2h,2h,2h^2\), whereas the untransformed \((2,2)\) range can be \(4h+2h^2\). The sign is exactly the \(h^2\)-scale contrast. An independent interval over the untransformed entries can require precision \(h^2\) on \(O(h)\) variation, while these transformed support budgets allow target radii in their own raw scales. This is an exact control-variate geometry example, not a claim that physical exteriors satisfy rank-one proximity. Exterior confidence and canonical score remain unmeasured. The accompanying replay checks linear shear invariance of every ordered-pair polarization, exact paired variance identity, deterministic determinant interval error, and the rank-one-near support example using integer rational fixtures.
