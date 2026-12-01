# C14: one combined low-mode supplier on the original contour

This is a companion to [the reflected low-four criterion](c14_reflected_low_four_tail_criterion.md). It neither estimates the physical tail nor assumes a critical mass. Let $D_\pm=D_W(\pm\delta)$, let $\sigma_j^\pm$ be their singular values in increasing order, and keep $s=(\prod_{j=1}^4\sigma_j^+)^{1/4}$, $R_>=(\prod_{j=5}^{12V}\sigma_j^-/\sigma_j^+)^{1/2}$ and $E_-=\{P(-\delta)<0\}$. On $E_-$, $\delta\le s\le s_*=\sqrt{2\delta(\sqrt{8\delta}+\delta)}$. Denote the original same-action Haar weight by $w$, the original signed partition by $Z_-$, and the positive reflected Pfaffian by $P_+$.

## Only one joint cumulative estimate is needed

For $u\in[\delta,s_*]$ define
$$
 W_N(u)=\frac{1}{Z_-}\int w P_+R_>\,\mathbf1_{E_-}\mathbf1_{s\le u}\,dU .
$$
This is a nonnegative cumulative mass with respect to the original compact contour, not a probability. With the notation of the companion note it is exactly $\Pi_>\nu_>(E_-\cap\{s\le u\})$. Thus it suffices to prove a **single** envelope
$$
 W_N(u)\le A_N u^p,\quad p>2,\qquad
 \sup_N A_N\delta_N^{3p/4}<\infty .
$$
No separate tight bound on $\Pi_>$ or on the tilted probability is required. Indeed layer cake gives
$$
 \frac{Z_{\rm abs}}{Z_-}-1
 \le 2 B(\delta)\left[s_*^{-2}W_N(s_*)+
      2\int_\delta^{s_*}u^{-3}W_N(u)\,du\right]
 \le 2B(\delta)\frac{p}{p-2}A_Ns_*^{p-2}.
$$
Since $s_*=O(\delta^{3/4})$ and $B(\delta)=O(\delta^{3/2})$, this is $O_p(A_N\delta^{3p/4})$. The integrated first inequality is weaker than any power envelope; a certified finite upper step table on dyadic thresholds, charging the lower endpoint of each bin for $s^{-2}$, can replace the power assumption. Every estimate retains the original signed denominator; $p>2$ is a sufficient device, not a necessary exponent or a predicted spectral law.

For periods $N^4$ and a separately verified $\delta_N\asymp 1/\log N$, this supplier allows $A_N=O((\log N)^{3p/4})$. A bound growing as a positive power of $N$ does not suffice at that mass scale. The finite reflected transfer theorem alone gives $W_N(u)\le ((1+\delta)/(1-\delta))^{6V}\mu_+(E_-\cap\{s\le u\})$; the comparison loses a factor exponential in $V\delta$. It cannot certify the required scaling from a merely polynomially small geometric tail. Neither this example of scale nor the supplier establishes that the critical mass has the stated asymptotic form.

## A checkable spectral super-event and the actual obstacle

Let $K=\operatorname{Re}D_W(0)=K_\mathrm{scalar}\otimes I_4$. Positive-mass accretivity gives $\sigma_1^+\ge\delta+\lambda_{\min}(K_\mathrm{scalar})$; consequently $s\le u$ implies $\lambda_{\min}(K_\mathrm{scalar})\le u-\delta$. This replaces the four-singular-value selection by a single gauge-invariant covariant-Laplacian test if the stronger resulting cumulative upper estimate is accessible. Any such supplier must still bound the measure of these events weighted by $P_+R_>$ **relative to $Z_-$**. A count of low eigenvalues, pointwise $\lambda_{\min}$, Haar-null singular fields, or probabilities of these events under Haar alone do not bound this weighted mass. Likewise a lower bound on $Z_-$ alone does not show that the high-product weighted event is small.

## Exact toy separating pressure and probability

The replay constructs two declared three-atom auxiliary laws with identical cutoff probability and identical low spectral values $s=1/8,1/4,1$, but with high weights arranged so that $\Pi_>\nu_>(s\le1/4)$ differs. This is a finite arithmetic witness, not a Wilson ensemble. It is why an unnormalized or reduced probability table without its common pressure factor is not a supplier.

Run: python3 -I -B c14_joint_weighted_tail_fixture.py.
