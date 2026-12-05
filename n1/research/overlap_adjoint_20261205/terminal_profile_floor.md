# A positive comparison on the physical terminal rows

Issue #305, C14. Li Botao (operator), OpenAI Codex (derivation) and the separately attributed [rank and profile review](limited_rank_floor_review.md). Input main `5d3cf602455d5b6c8211b55625a2f04f5bea3fd4`. Fix the original terminal rank $r=12\cdot32^4$, the full gauge law $d\mu_\beta$, $b=N/32$, and the physical centered strength $x_b=2/(b+1)$. The positive test below is necessary and sufficient for uniform normalization of the terminal algebra at this resolution. It only uses response in the actual terminal rows. A uniform finite-volume result over the full gauge law is still needed.

### The normalized terminal polynomial

For $D$ the fine overlap, $C$ its charge matrix, and $Q_b$ the original coisometric rows, use the already established centered polynomial
$$
 F_U(x)=(1-x)^{r/2}\operatorname{Pf}\!\left(C[D+xQ_b^*Q_b/(1-x)]\right).
$$
It is interpreted polynomially at complex arguments. At the physical strength the complete top word is $T_b=[(1+b^{-1})/2]^{r/2}F_U(x_b)$ and $F_U(0)=p_0(U)$. The original physical source bound controls every terminal word by a cutoff-independent multiple of $T_b$. Conversely $T_b$ is itself an allowed word. [Full source and contact normalization](terminal_normalization_equivalence.md)

If a fine zero vector is invisible to the terminal rows, $F_U$ vanishes identically. Otherwise write $d=\dim\ker D$ and let $\Pi_0$ project onto this kernel. On the orthogonal complement of $Q_b\ker D$ in the terminal space, let $i\lambda$ denote the distinct positive-imaginary eigenvalues of the compression of $Q_b[D^+-(1-\Pi_0)]Q_b^*$, with $D^+$ the inverse off the kernel and zero on it. If $k_\lambda$ is half the multiplicity of $i\lambda$, the [original residue formula](terminal_quadratic_response.md) reads
$$
 F_U(x)=A_U x^{d/2}\prod_{\lambda>0\ {\rm distinct\ frequencies}}
 (1+x^2\lambda^2)^{k_\lambda}.
$$
Here $A_U$ is the product of the square roots of the nonzero fine singular values times $\det_{Q_b\ker D}(Q_b\Pi_0 Q_b^*)^{1/2}$. The $k_\lambda$ are positive integers and $d/4$ is integral at zero center background. The degree gives $d/4+\sum_{\lambda>0\ {\rm distinct\ frequencies}} k_\lambda\le r/4$.

For $x>0$ let $\mathcal M_U(x)$ be the same product after replacing each $(1+x^2\lambda^2)$ by $\max(1,x^2\lambda^2)$, and set it to zero if $F_U$ vanishes identically. Then
$$
 p_0\le \mathcal M_U(x)\le F_U(x)\le 2^{r/4}\mathcal M_U(x),\qquad
 \mathcal M_U(0)=p_0 .
 \tag{1}
$$
The [single positive Pfaffian construction](limited_rank_floor_review.md) realizes this expression with a positive semidefinite insertion on the original rows, including its exact charge-normalized contact. In particular it does not lift a macroscopic set of magnetic modes that the rows cannot see. If $S$ is the [exact retained chiral operator](local_retained_schur.md), all these expressions on $D$ equal the corresponding expressions on $S$ multiplied by the same strictly positive hard Pfaffian. Indeed the equality holds for the original polynomial at every strength, hence also for the representation below. Orthogonal projection of the original $Q_b$ rows onto the retained space preserves those rows exactly.

### Finite evaluation through the original Pfaffians

On a field with $F_U$ nonzero, the angular geometric mean of $|F_U(xe^{i\theta})|$ is $\mathcal M_U(x)$ by Jensen's scalar identity $\int_0^{2\pi}\log|1+v e^{2i\theta}|\,d\theta/(2\pi)=\log\max(1,v)$. There is a deterministic, finite relative bound even at a zero on that circle. For an integer $M\ge1$ select $M$ phases by
$$
 e^{2i\theta_j}=-\exp[i(2j+1)\pi/M],\qquad 0\le j<M.
$$
The choices of square root have the same moduli. Since $\prod_{j\ {\rm phases}}(1+v e^{2i\theta_j})=1+v^M$, one obtains
$$
 \mathcal M_U(x)\le
 \left(\prod_{j\ {\rm phases}}|F_U(xe^{i\theta_j})|\right)^{1/M}
 \le 2^{r/(4M)}\mathcal M_U(x).                               \tag{2}
$$
For $v\ge0$ none of the selected factors vanishes. If the polynomial vanishes identically then both sides are zero. The geometric mean is taken at the same gauge field, before integration. Finite $M$ thus gives a certified multiplicative error in the original vacuum units for this profile observable; the remaining gauge integral is unrestricted.

### One bounded count under a positive gauge measure

For $x>0$ use the gauge probability with density proportional to $\mathcal M_U(x)d\mu_\beta$. Define the integer
$$
 n_U(x)=d/4+\sum_{\lambda>0\ {\rm distinct\ frequencies}}
 k_\lambda\,\mathbf1_{\{x\lambda>1\}} .
$$
Set it to zero on the zero-weight fields with identically vanishing polynomial. This convention at threshold uses strict inequality. It equals the number of quartets of zero modes plus the indicated multiplicities of terminal frequencies, and lies between zero and $r/4$.

The uniform bound on every physical fixed-resolution terminal coefficient divided by $Z_0=\int p_0\,d\mu_\beta$ is equivalent to the existence of constants $0<\rho,\delta<1$ such that eventually
$$
 \mathbb E_{\mathcal M(\rho x_b)} n_U(\rho x_b)\le1-\delta .
 \tag{3}
$$
Indeed when $n_U(x)=0$ on the support, $d=0$ and $\mathcal M_U(x)=p_0$. Hence (3) implies $Z_0/\int\mathcal M_U(\rho x_b)d\mu_\beta\ge\delta$. By the fixed degree, $\mathcal M_U(x_b)\le\rho^{-r/2}\mathcal M_U(\rho x_b)$, and (1) proves the required bound. Conversely suppose $\int\mathcal M_U(x_b)d\mu_\beta\le H Z_0$. On $n_U(\rho x_b)\ge1$ at least one full power of the squared strength is active at both ends, so $\mathcal M_U(\rho x_b)\le\rho^2\mathcal M_U(x_b)$. As $\int\mathcal M_U(\rho x_b)d\mu_\beta\ge Z_0$, the left side of (3) is at most $r\rho^2 H/4$. A sufficiently small fixed $\rho$ gives the margin. This equivalence retains detected topological sectors, including their contribution $d/4$ in (3).

On the [thermal magnetic families](magnetic_source_separation.md), the fine gap gives $d=0$ and $\lambda\le C_\delta N+1$. Thus $\rho x_b\lambda\le 1$ on the entire family for sufficiently small fixed $\rho$; the count in (3) vanishes there. On the same fields the homogeneous compensated two-mass ratio tends to zero exponentially. The remaining task is to control (3) over the original gauge variables with the indicated positive source density.

Signed by OpenAI Codex.
