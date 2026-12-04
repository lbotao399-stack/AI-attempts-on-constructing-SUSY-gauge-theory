# Lifted absolute Ward covariance across actual exteriors

Let \(X\) be the true frozen links together with the selected link's real component in its Wilson staple frame (if the staple vanishes, use any measurable axis). The positive reference under consideration is the **existing** original absolute-source law. Conditional on \(X\), the underlying Wilson sphere is uniform and the reference density on the transverse sphere is \(A/a\), where \(A=\sum_j\lambda_j|p_j|\), \(\lambda_j>0\), \(a=\int A\,d\sigma>0\), and \(p_j\) are the original oriented native rows. The marginal law \(\pi(dX)\) already includes the true fiber mass \(a\) and all exterior factors. No flat pilot substitutes for it. Fibers with \(a=0\) have zero \(\pi\)-mass. Let \(\Lambda=\operatorname{diag}(\lambda_j)\), \(N=\int p\,d\sigma\), \(r=N/a\), \(v=\sum_j\lambda_j|N_j|\). Then \(0\le v\le a\) and \(\|\Lambda r\|_1=v/a\).

## Adaptive fiber allocations preserve exact exterior weights

For each \(X\), choose an integer \(M(X)\ge1\) before seeing any sampled angle or orientation (a separate pilot may be frozen). From the degree-validated positive design write \(D(R)=\sum_iw_i A(Rn_i)\), so \(E_{\rm Haar}D=a\) and \(D\ge v\) by the exact signed design and triangle inequality. Under the base product Haar law draw \(M\) orientations and set \(D_M=M^{-1}\sum_iD(R_i)\). The correct tilted law is exactly \(D_M/a\) times the base law: choose one of these \(M\) slots uniformly, supply its ordinary node/coset size-biased lift using the existing conditional physical angle, and draw the other slots Haar. Output \(Y=N/D_M\); never average raw \(p/A\) on the Wilson-only sphere. This construction leaves \(\pi\) unchanged because the fiber bias integrates to one, including when \(M\) is not constant. The conditional mean is \(r\). If \(v=0\), \(N=0\) and the reading is identically zero on the size-biased law (all \(D_M=0\) points have zero mass). Otherwise,
\[
 \operatorname{Cov}(Y\mid X)=r r^T e_M(X),\qquad
 e_M=E_{\rm base}\frac{(D_M-a)^2}{aD_M}\le
  \frac{\operatorname{Var}_{\rm Haar}D}{M a v}.
\]
If an arbitrary coupling of the \(M\) rotations retains Haar marginals, the same size bias works, by appending conditional draws of the other rotations given the selected slot. Replace \(\operatorname{Var}_{\rm Haar}D/M\) by the actual coupled variance of \(D_M\); independence is not needed *inside* this lift. For example with the base \(R_j=R G_j\), fixed rotations \(G_j\), recover \(R\) from the size-biased selected slot by multiplication by \(G_j^{-1}\). The resulting combined sphere design can use a smaller certified harmonic tail. The *physical histories*, in contrast, must remain independent wherever the target calls for them.

## Uniform safeguard even without a positive vacuum lower bound

Set \(\rho(X)=\operatorname{Var}_{\rm Haar}D/a^2\). The normalized rank-one conditional excess satisfies
\[
 \Lambda\operatorname{Cov}(Y\mid X)\Lambda
 \preceq \frac{\rho(X)}{M(X)}\frac{v(X)}{a(X)}I .
\]
This follows from the previous bound and \(\|\Lambda r\|_2^2\le(v/a)^2\); the zero numerator case is already handled. Thus uncertainty about small signed vacuum or tiny \(v\) does not cause a spurious infinite **absolute row variance**. The directional excess measured relative to a nonzero tiny signal can still be larger.

For a native angular polynomial of degree at most \(d\), the spherical harmonic projection kernel
\(K_d(n,m)=\sum_{\ell=0}^d(2\ell+1)P_\ell(n\cdot m)\) reproduces it under normalized sphere area, and \(|K_d|\le(d+1)^2\). Hence \(|p_j(n)|\le(d+1)^2\int|p_j|d\sigma\) and \(D(R)\le(d+1)^2 a\). With its true mean \(a\), \(\rho\le(d+1)^2-1\) because \(D^2\le(d+1)^2 aD\). This gives \(\rho\le120\) for degree 10 on all exteriors and radial values, not a typical field assumption. The simpler bound \(\operatorname{Cov}(Y\mid X)\preceq S=\Lambda^{-2}\) also follows pointwise from \(\|\Lambda Y\|_1\le1\). In particular, if an honestly validated good exterior/radial event \(G\) has a sharper cap \(u(X)\ge\rho v/a\), then
\[
 \Lambda E_\pi[\operatorname{Cov}(Y\mid X)]\Lambda
 \preceq
 \left[E_\pi(1_G u/M)+E_\pi(1_{G^c}\min(1,120/M))\right]I .
\]
Only the true \(\pi\) mass of \(G^c\) controls its contribution. A calibration at one radius and one exterior is not a bound on this mass. Constants vary with degree but not volume or \(\beta\), because this statement is at a fixed genuine staple frame/radial value, with tilt already retained in \(\pi\).

## Exterior floor, independent-history impact, and adaptive throughput

The global covariance is exactly \(\Sigma_M=\Sigma_X+\Delta_M\), where \(\Sigma_X=\operatorname{Cov}_\pi(r)\) and \(\Delta_M=E_\pi[\operatorname{Cov}(Y\mid X)]\). Thus any improvement from increasing orientation count affects only the latter. For *any* exact coarser exterior tag \(T\), \(\Sigma_X\succeq\operatorname{Cov}_\pi(E_\pi[r\mid T])\). This gives a falsifiable lower floor if the calibrated shell directional means and weights are different. Toy negative control: two equiweighted exteriors with constant-in-angle rows \(p=\pm1\), \(A=1\), give exactly \(D_M=1\) for every \(M\) but global row variance 1. This is a logical control, not a physical field claim.

For the exact signed symmetric quadratic \(B\) on two independently sampled row tapes, use the unbiased off-diagonal \(U\)-statistic, with true \(\mu=E_\pi r\). In a sample of size \(n\ge2\) its variance is
\[
 V_B(\Sigma)=4\mu^TB\Sigma B\mu/n+
   2\operatorname{tr}(B\Sigma B\Sigma)/(n(n-1)).
\]
Each increment over full angular conditioning is nonnegative. More precisely, putting \(\Sigma=\Sigma_X+\Delta_M\), the increment is at most \(\operatorname{tr}(H_B\Delta_M)\) where
\[
 H_B = 4B\mu\mu^TB/n + 4BSB/(n(n-1)).
\]
Indeed \(\Sigma\preceq S\) by pointwise normalized support, \(2\Sigma_X+\Delta_M\preceq2S\), and the quadratic increment is exactly \(\operatorname{tr}[(B\Delta_MB)(2\Sigma_X+\Delta_M)]\). Replace \(\mu\mu^T\) by \(S\) for a guaranteed envelope with unknown mean. A positive weighted sum of readers uses the corresponding positive sum of these matrices. The bound is therefore minimized by allocating work to the actual signal direction rather than merely the largest local accept rate.

For each fiber let the per-orientation cost \(c(X)>0\) be fixed, and use a certified local bound
\[
 \alpha(X)\ \ge\
 (r^T H_Br)\operatorname{Var}_{\rm Haar}D/(a v)
\]
on \(v>0\), with \(\alpha=0\) on \(v=0\). Other justified envelopes for the same directional cost are allowed. With total expected work cap \(C\ge E_\pi c\), minimization of the relaxed upper bound \(E_\pi[\alpha/M]\) over \(M\ge1\), \(E_\pi[cM]\le C\), has the clipped-root solution \(M_*=\max(1,\sqrt{\alpha/(\nu c)})\) for a positive dual multiplier \(\nu\) meeting the budget, when it exists. This follows by minimizing \(\alpha/m+\nu c m\) pointwise and integrating its inequality. The zero-cost-in-variance fibers stay at one; saturation or an unbounded numerical allocation can instead use a fixed finite cap and clip from above. Rounding \(M_*\) upward preserves its variance bound and adds at most \(E_\pi c\) work; rounding down respects the budget with at most a factor two loss on this objective. Neither the optimality criterion nor \(M\) may be tuned to the production orientation after acquisition without modeling the resulting bias. No true exterior \(\pi\), native absolute ambient variance, mixing, Ward sign or official score is inferred here.
