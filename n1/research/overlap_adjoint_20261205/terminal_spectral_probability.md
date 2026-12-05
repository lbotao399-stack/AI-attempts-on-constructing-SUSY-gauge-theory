# The remaining massless normalization as a finite-dimensional spectral probability

Issue #305, adjoint overlap C14. Codex under Li Botao. Keep the full terminal projection, $r$ terminal coordinates, $Q_b$, $P$, $c_b$ and the true top-source density $T_b$ of [the terminal criterion](terminal_normalization_equivalence.md). This calculation takes place at zero mass and zero center background.

At fine fields with $T_b(U)>0$ the shifted matrix $D+tP$ is invertible, with $t=(bc_b)^{-1}$. Define the terminal skew kernel by its original charge matrix $C$ times the Schur operator
$$
 D_b=c_b^{-1}\big[1-tQ_b(D+tP)^{-1}Q_b^T\big].
$$
Completing the square in the exact physical Gaussian gives the terminal density $T_b(U)\exp(\chi_b^T C D_b\chi_b/2)$ on those fields. Integration over all terminal Grassmann variables recovers
$$
 T_b(U)\operatorname{Pf}(CD_b)=\operatorname{Pf}(CD).
$$
On $T_b=0$ every terminal coefficient vanishes by the previously proved inequality. Thus the probability with density proportional to $T_b(U)\prod_pW_\beta(U_p)$ sees the entire original source hierarchy at this terminal resolution, including fine vacuum-null fields.

A uniform *upper* spectral bound for the actual terminal operator needs no uniform bound for the fine shifted inverse. For invertible $D$, $D^{-1}=1+K$ with $K^*=-K$, by $D+D^*=2D^*D$ and normality. Inverting the Gaussian covariance at the terminal resolution gives
$$
 D_b^{-1}=c_b 1+b^{-1}Q_b D^{-1}Q_b^T
 =\tfrac{1+b^{-1}}2\,1+b^{-1}Q_bKQ_b^T .
$$
Its Hermitian part is the first term. To include all original fields of positive $T_b$, apply the same argument to $D+\epsilon 1$ and then let $\epsilon\downarrow0$. In that argument only accretivity of $(D+\epsilon 1)^{-1}$ is needed, giving the universal bound $\|D_{b,\epsilon}\|\le c_b^{-1}\le3$. For the sharper bound observe directly that each eigenvalue $z$ of $D$ obeys $\mathrm{Re}\,z=|z|^2\in[0,1]$. Hence
$$
 \mathrm{Re}\,(z+\epsilon)^{-1}- (1+\epsilon)^{-1}
 =
 \frac{\epsilon(1-|z|^2)}{(1+\epsilon)|z+\epsilon|^2}\ge0.
$$
Normal functional calculus, coisometry and the previous covariance formula now give $\|D_{b,\epsilon}\|\le[c_b+1/(b(1+\epsilon))]^{-1}$. Since $D+tP$ is invertible on $T_b>0$, its Schur formula converges there. Thus $\|D_b\|\le2/(1+b^{-1})<2$ at every such field, including those with zero modes. The Pfaffian is nonnegative by the physical vacuum identity above. Its square is the determinant in modulus, so it is the product of the square roots of the $r$ singular values of $D_b$. In particular integrating the vacuum identity gives the explicit lower bound
$$
 \frac{\int dU\,\prod_pW_\beta\,T_b}{Z_0}
 \ge [(1+b^{-1})/2]^{r/2}.
$$
This bound concerns the entire top coefficient; the open vacuum-null contribution in the earlier theorem is still only known to be strictly positive at each finite cutoff.

Let $\mathbb P_b$ be that positive normalized top-source gauge probability and let $s_{\min}(D_b)$ be the least singular value. The missing **upper** bound in the terminal criterion is exactly equivalent to the existence of constants $\delta>0,p>0$, independent of the fine cutoff, for which
$$
 \mathbb P_b\{s_{\min}(D_b)\ge\delta\}\ge p .
$$
Indeed this implies $\mathbb E_b\operatorname{Pf}(CD_b)\ge p\delta^{r/2}$, whose reciprocal is the required ratio. Conversely suppose this expectation is at least $h>0$ uniformly. Since the random Pfaffian is bounded above by $2^{r/2}$, the probability that it is at least $h/2$ is at least $h/(2\cdot2^{r/2})$. On that event its square is at most $2^{r-1}s_{\min}(D_b)$, so the stated assertion holds with $\delta=h^2/2^{r+1}$. For each lattice the flat thermal anchor and a neighborhood show that the event has positive probability for some threshold. The known lower bound on that neighborhood has a cost growing with the microscopic volume; it supplies no common $p$. Thus a proof of this one good-event probability would settle the fixed-resolution terminal normalization. The joint changing-resolution and multiscale estimates would still require their own bounds.

Signed by Codex.
