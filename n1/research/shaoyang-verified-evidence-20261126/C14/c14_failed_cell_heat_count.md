# C14: weighted number of failed cells via deterministic heat-kernel delocalization

This is a geometric refinement of [contractible-loop anchored gaps](c14_contractible_anchor_gap.md) inside the [joint original-contour weighted supplier](c14_joint_weighted_tail_supplier.md). There is no estimate of the weighted cell statistics. All scalar operators below are the original covariant Wilson Hermitian part with the original signed temporal seam; no seam is removed from the physical operator.

## Failed-cell count, not just a union event

Fix disjoint cells and a deterministic anchored-gap threshold $\gamma>0$ for each good cell, using its internal edges. Let $B$ be the union of failed cells, with $|B|$ the number of failed sites counted with cell sizes. Since the intercell edge energies are nonnegative, every section obeys
$$
 \langle f,Kf\rangle\ge\gamma\|1_{B^c}f\|_2^2.
$$
Let $P_\zeta=1_{[0,\zeta]}(K)$, with $0\le\zeta<\min(\gamma,8)$. In particular each unit low-energy eigenvector has mass at least $1-\zeta/\gamma$ on $B$. Restriction to $B$ is injective on the whole low-energy subspace, so $\operatorname{rank}P_\zeta\le 3|B|$ for the original three-color scalar operator. This bound does not force $|B|$ to be extensive when there is only one low mode.

A sharper spatial conclusion uses the positive-lazy covariant operator $A=I-K/8$, with spectrum in $[0,1]$. Write $p_{2k}(x,x)$ for the return of the **comparison** scalar lazy walk on the unsigned periodic torus after $2k$ steps. This walk is not the gauge law. The triangle inequality in the path expansion implies $\|A^k(x,y)\|\le p_k(x,y)$ even with signed or noncommuting transport. For any site $x$, Cauchy–Schwarz and the semigroup property then give an eigenvector density bound
$$
 \|f(x)\|^2\le (1-\zeta/8)^{-2k}p_{2k}(x,x)=:C_k(\zeta)
$$
for unit eigenvectors with eigenvalue at most $\zeta$. More generally $P_\zeta\preceq(1-\zeta/8)^{-2k}A^{2k}$ by spectral calculus; hence the local color trace is at most $3C_k(\zeta)$. Tracing the failed-cell mass bound over a low basis yields
$$
 (1-\zeta/\gamma)\operatorname{rank}P_\zeta\le
       3|B| C_k(\zeta).
$$
For the existence of just one low eigenvalue, use its vector bound without the factor 3:
$$
 \mathbf1_{\{\lambda_{\min}K\le\zeta\}}
 \le \frac{\inf_{k\ge1} C_k(\zeta)}{1-\zeta/\gamma}\,|B|.
$$
This implication uses periodic scalar comparison only in the upper bound. Physical transport still has the antiperiodic spin sign and retains color.

At equal periods $N$, the exact comparison formula is
$$
 p_{2k}(x,x)=N^{-4}\sum_{j\in(\mathbb Z/N)^4}
   \left[1-\frac14\sum_\mu\sin^2(\pi j_\mu/N)\right]^{2k}
 \le\left(\frac1N+\sqrt{\frac{\pi}{2k}}\right)^4 .
$$
For the inequality center the frequencies, use $\sin(\pi|j|/N)\ge 2|j|/N$, and dominate the decreasing Gaussian sum by its integral. For $\zeta>0$ small, choosing $k$ of order $1/\zeta$ gives $C_k(\zeta)=O((N^{-1}+\sqrt\zeta)^4)$, with constants independent of period at fixed small upper bound on $\zeta$. Thus the count actually forces volume-order failure only at the diffusive scale $\zeta\lesssim N^{-2}$, provided $\zeta/\gamma$ is bounded away from 1. When the prefactor is below one, this improves the raw union bound per failed site; a directly proved bound on the weighted union can instead be used if it is sharper. This does not require independence of cell failures.

## Original high-weight integral, with the geometric estimate inserted

Since the four-low statistic obeys $s\le u\Rightarrow\lambda_{\min}K\le\zeta=u-\delta$, for $0\le\zeta<\gamma$ and $\zeta<8$ we obtain
$$
 W_N(u)\le \frac{\inf_k C_k(\zeta)}{1-\zeta/\gamma}\,
 \frac{\int wP_+R_>\,\mathbf1_{E_-}|B|\,dU}{Z_-}.
$$
Equivalently use the weighted failed-site fraction $|B|/V$ and multiply the prefactor by $V$. This **does not** control that moment; it does not remove the negative sign event, high attenuation, or physical signed denominator. In particular under a hypothesized $\delta_N\asymp1/\log N$ the useful $u$ up to $s_*$ need not be at the diffusive scale. A decay-in-$N$ tail, spatial mixing, or an actual critical trajectory cannot be inferred.

## Exact replay on the original lattice geometry

Run: python3 -I -B c14_failed_cell_heat_fixture.py. The fixture uses a $4^4$ lattice, original signed thermal seam and a compact center-axis adjoint rotation. It compares the exact rational eight-step covariant return matrix to the unsigned scalar Fourier return, checks the Fourier formula independently by a lazy path convolution, and checks the finite geometric thresholds. This is a deterministic stencil test, not a measure sampler.
