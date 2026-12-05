# Directional confidence intervals for the original signed native Ward contraction

Keep the same absolute-reference physical law \(\pi\propto A\,dW\), \(A=\sum_j\lambda_j|F_j|\), original complete finite raw vector \(F\), and symmetric reader \(B\) (with original orientation). The target is \(\theta=\mu^TB\mu\) for \(\mu=\mathbb E_\pi X\), where \(X=F/A\) or its exact conditional expectation under \(\pi\). No unsigned proxy or ratio of independent raw sample means replaces this target. Every such \(X\) obeys \(\sum_j\lambda_j|X_j|\le1\), so for a real direction \(l\),
\[
  |l^TX|\le R_l:=\max_j \frac{|l_j|}{\lambda_j}.
\]
A sharper available range can replace this support bound.

## A pilot direction and an explicit variance upper confidence bound

Choose a center \(c\) and any invertible change of coordinates \(T\) using only a pilot draw, or choose them deterministically. Freeze them before calibration and estimation. For each direction \(l\) among \(Bc\) and the rows of \(T\), use \(K\) independent pairs \((U_i,V_i)\) of identically initialized outputs from the actual Gibbs implementation (pairs can be shared across directions). Write \(\tilde\pi\) for their common marginal law. The quantities
\[
 Y_{l,i}=\tfrac12[l^T(U_i-V_i)]^2\in[0,S_l],\qquad S_l=2R_l^2
\]
have mean \(v_l=\operatorname{Var}_{\tilde\pi}(l^TX)\). For any \(\tau>0\) fixed after seeing the pilot but before calibration, convexity gives \(e^{-\tau Y/S}\le 1-(1-e^{-\tau})Y/S\). Markov's inequality for the product of the independent exponential factors yields, with failure probability at most \(\alpha_l\),
\[
 v_l\le v_l^*
 :=\min\!\left\{R_l^2,\,
 \frac{\tau\bar Y_l+(S_l/K)\log(1/\alpha_l)}{1-e^{-\tau}}\right\}.
\]
Indeed \(\mathbb E\exp[-\tau\sum Y_i/S]\le
\exp[-K(1-e^{-\tau})v_l/S]\). Optimize over a finite fixed grid of \(\tau\)'s only after splitting the failure budget. If \(R_l=0\), take zero variance and radius.

Use a separate \(n\)-draw estimation batch with the same law \(\tilde\pi\), and let \(\bar X\) be its mean. Conditional on the pilot and successful calibration, ordinary scalar Bernstein gives the simultaneous directional estimates (sum the declared failure budgets)
\[
 |l^T(\mu-\bar X)|\le b_l :=
 \sqrt{2v_l^* t_l/n}+\frac{4R_l t_l}{3n}+\delta\,\operatorname{osc}(l^T X),
 \qquad t_l=\log(2/\eta_l).
\]
The centered individual fluctuation is at most \(2R_l\), so the stated linear term suffices by directly inverting the exponential bound \(e^{-nx^2/(2(v_l^*+2R_lx/3))}\). The last term is the deterministic bias under \(\|\tilde\pi-\pi\|_{\mathrm{TV}}\le\delta\) in the supremum-over-events convention. It is an additive directional cost, not a failure probability multiplied by the number of histories. An independently proved smaller bias for the actual reader may be substituted. With exact equilibrium draws use \(\delta=0\). If \(X\) is a conditional projection, compare its bounded output law under the same projection (including any independent auxiliary randomness); data processing preserves the TV bound. No independence within a single Markov trajectory is presumed.

## Signed certificate with a quadratic remainder

Set \(d=T(\bar X-c)\), \(E=T(\mu-\bar X)\), and \(C=T^{-T}BT^{-1}\). Use the simultaneous bounds \(|E_i|\le b_{T_i}\), \(|(Bc)^T(\mu-\bar X)|\le b_{Bc}\). The exact expansion about the frozen center gives
\[
 \theta-\bar X^TB\bar X
 =2(Bc)^T(\mu-\bar X)+2d^TCE+E^TCE .
\]
Consequently a verified interval centered at \(\bar X^TB\bar X\) has radius
\[
 2b_{Bc}
 +2\sum_i |(Cd)_i|\,b_{T_i}
 +\sum_{i,j}|C_{ij}|\,b_{T_i}b_{T_j}.
\tag{1}
\]
The quadratic estimator's possible finite-sample bias is already covered by this identity; it is not assumed unbiased. The first-order term depends on the observed variance of the actual oriented reader \(Bc\), while the remaining terms are \(O(n^{-1})\) up to log factors if the pilot is comparable in size, the burn bias negligible, and coordinates fixed. This can be much sharper than bounding individual independent-pair readings on the raw scale. A second independent confidence interval built from the old pair estimator may be intersected after preregistering its share of the failure probability. For doubling epochs, use fresh held-out batches and summable failure budgets; a claimed sign then remains valid at an arbitrary stopping epoch by a union bound. Unchecked reuse of the pilot as an estimation batch would invalidate the confidence proof.

## Exact scope

The empirical procedure does not need a deterministic spectral certificate for the numerator and does not drop any actual Ward source row. It still needs certified burn bias with independent restarts, or exact equilibrium inputs. Large worst-case full-sweep bias is not improved by the concentration algebra. The directional interval can be projected under the exact native absolute Gibbs or translation conditional laws, but this note does not assert that the physical origin-exterior mean is negative, sample the \(N=36\) ensemble, or close a score gate. The companion computes exact rational paired-difference variance and sparse signed-reader expansions on native-shaped signed simplex fixtures, including fixtures where the first variation cancels identically while nonzero row variances remain.

Replay: 7,299 exact rational comparisons over 384 signed seven-row fixtures, plus the explicit zero-first-variation control.
