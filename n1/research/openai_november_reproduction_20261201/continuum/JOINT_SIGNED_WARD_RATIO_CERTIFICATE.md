# Common-history covariance for a sign certificate, not a common-history determinant

This is a finite-cutoff certificate for the original B08 signed Ward numerator and determinant. Use the complete saturated two-row coefficients of [the fixed-negative-mass regular reference](../majorana_elimination/regular_reference_ward_moments.md), with the temporal/spatial origin averages and all ordered electric/magnetic leaves and seam signs retained. The reference probability is \(\nu_*\) of that note and each sampled row has only its prescribed \(|p_*|\) denominator. Write
\[
 r=(-s_1,-s_2),\quad c=(c_1,c_2),\quad t=(\tau_1,\tau_2)
\]
for the per-history random real row vectors (here \(t\) denotes a row vector, not the temporal clock); use bars for their \(\nu_*\) means. Thus
\[
 d=(P_*,W_*)=(\bar r\wedge\bar t,\bar c\wedge\bar t)
            =Z_*^{-2}(P,\widehat\delta).
\]
Multiplying by \(Z_*^2/Z_N^2>0\) gives the original physical normalized pair. Every sign comparison below is homogeneous in this common factor and the ratio \(P_*/W_*=\mathfrak m_N\) is exact. No approximation of a partition or line coefficient is made. This does not identify \(Z_*\) with \(Z_N\), or give a numerical lower bound on \(|\widehat\delta|/Z_N^2\) under a change to a different comparison theory.

For \(n\ge2\) **independent complete histories** \(X_i\), form the symmetric vector kernel
\[
 h(x,y)=\tfrac12\big(r(x)\wedge t(y)+r(y)\wedge t(x),\
                        c(x)\wedge t(y)+c(y)\wedge t(x)\big).
\]
Its order-two statistic is \(D_n=\binom n2^{-1}\sum_{i<j}h(X_i,X_j)\). Different summands can reuse samples, but each product always uses two independent histories: the nonlinear same-history determinant is not substituted. The statistic is computable in \(O(n)\) row operations:
\[
 D_n=\frac{n}{n-1}(\bar r_n\wedge\bar t_n,\bar c_n\wedge\bar t_n)
       -\frac1{n(n-1)}\sum_i (r_i\wedge t_i,c_i\wedge t_i).
\]
In particular the simpler plug-in determinant of sample means is not exactly unbiased. Its bias is \(n^{-1}(\mathbb E(r\wedge t)-P_*,\mathbb E(c\wedge t)-W_*)\), not necessarily controlled relative to \(d\) just by high precision in marginal means.

## Exact centered two-history error

Let \(\ell(x)=\mathbb E_Y h(x,Y)-d\), \(b(x,y)=h(x,y)-d-\ell(x)-\ell(y)\). Then \(\mathbb E\ell=0\), \(\mathbb E_Yb(x,Y)=0\) almost surely, and
\[
 \operatorname{Cov}(D_n)=\frac4n\operatorname{Cov}(\ell(X))+
                   \frac{2}{n(n-1)}\operatorname{Cov}(b(X,Y)).
 \tag{1}
\]
Indeed \(D_n-d=(2/n)\sum_i\ell(X_i)+\binom n2^{-1}\sum_{i<j}b(X_i,X_j)\). Centering and conditional centering kill every covariance between distinct pair terms, even those sharing one index, and between every linear and pair term. This realizes both independent histories rather than relying on independence of the final kernel observations. For \(n\) even, averaging \(n/2\) disjoint pairs instead gives the same \(4/n\) factor on \(\operatorname{Cov}(\ell)\) but \(2/n\) on \(\operatorname{Cov}(b)\).

For the signed residual \(D_a=P_*-a W_*\), let \(u=r-a c\), \(\delta u=u-\bar u\), \(\delta t=t-\bar t\). Its projections are explicitly
\[
 \ell_a(x)=\tfrac12(\delta u(x)\wedge\bar t+\bar u\wedge \delta t(x)),\qquad
 b_a(x,y)=\tfrac12(\delta u(x)\wedge \delta t(y)+\delta u(y)\wedge\delta t(x)).
\]
In (1) the residual therefore uses **one** quadratic form of the joint covariance, not separate worst errors of two determinants when they share \(t\). Simultaneously replacing \(u\) by \(u-\zeta t\) for a fixed real \(\zeta\) cancels exactly for *every symmetric pair*, since \(t(x)\wedge t(y)+t(y)\wedge t(x)=0\). It also cancels in the two centered projections. Separate absolute bounds on the two orientations would lose this invariance. If \(\bar u,\bar t\) and all fluctuations share one probe line, both projection variances vanish, without supposing that the individual rows are stable. More generally, if the first projection is zero but the second is nonzero, the root-mean-square error is of order \(n^{-1}\), rather than \(n^{-1/2}\).

The fundamental center conditioning in the donor may be applied **on each history before this calculation**. For an independent pair \(X,Y\) and a one-history sigma algebra \(\mathcal A\), \(h(\mathbb E[X|\mathcal A_X],\mathbb E[Y|\mathcal A_Y])=\mathbb E[h(X,Y)|\mathcal A_X,\mathcal A_Y]\), where conditioning the histories means conditioning their six real row components. Independence proves this identity by bilinearity. Each first projection and each second projection likewise becomes its own conditional expectation. Both covariances in (1) then decrease in positive-semidefinite order, not only each scalar kernel's absolute moments. This argument does not permit sharing center signs between the two histories.

## A simultaneous residual and determinant criterion

Use any deterministic covariance upper bound \(G\succeq\operatorname{Cov}(D_n)\); for example the donor's fixed-negative-mass row moments give a conservative \(G=C_{d_0}\beta^{-8}n^{-1}I_2\), with the constant required explicitly for numerical certification. Put \(k=\operatorname{rank}G\). For \(0<\eta<1\), except with probability at most \(\eta\), the error lies in the ellipsoid
\[
 \bigl\{G^{1/2}v:\ \|v\|^2\le k/\eta\bigr\}.
\]
Indeed the error is centered, is almost surely orthogonal to the kernel of \(G\), and its mean squared length after applying \((G^\dagger)^{1/2}\) is at most \(k\). If \(G=0\) the error is identically zero. Thus every linear residual simultaneously has error at most
\(\rho(z)=\sqrt{(k/\eta)z^TGz}\) in direction \(z\).
For either sign \(\sigma=\pm1\) and a target \(b>0\), let
\[
 z_0=(0,\sigma),\quad z_\pm=(\pm1,b\sigma).
\]
If \(z_j\cdot D_n>\rho(z_j)\) for all three directions, then \(\sigma W_*>0\) and \(|\mathfrak m_N|<b\) at that same original mass and cutoff. Taking \(b=b_N/N\) evaluates the intended small-ratio criterion directly. For a numerator endpoint sign use only direction \((\pm1,0)\); independent enclosures at a finite list of endpoint masses use the sum of assigned failure probabilities, with no claim to control the possible-zero region in between. The same inequalities apply to deterministic, rigorously bounded residual errors under their stated norms (no sampling interpretation then needed).

No actual sign at the fixed negative endpoint is obtained here. As direct counterexamples to a purely variance-based sign inference, take deterministic \(t=(0,1), c=(1,0), r=(\pm a,0)\) for \(a>0\), scaling all rows down if necessary to satisfy any upper row envelope. Both fixtures have identical centered covariance zero and nonzero determinant, but opposite signed numerator. Separately, a two-history example in the verifier has nonzero linear-free pair variance even though each history's wedge is zero. These are structural finite fixtures, not Wilson field assignments. The remaining work is to prove a signed native mean margin or obtain rigorous sample/error enclosures at suitable original masses with controlled comparability on a common trajectory. Fixed \(d_0>0\) moments cannot be extrapolated to \(m_N\to0\); nothing here grants deterministic uniform continuum credit or changes the score.
