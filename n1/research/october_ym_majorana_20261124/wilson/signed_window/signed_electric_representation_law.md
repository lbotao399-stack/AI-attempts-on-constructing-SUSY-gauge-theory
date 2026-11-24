# Positive electric representation law at every vanishing Wilson mass

OpenAI Codex, independent scoring reviewer. Use the positive electric transfer of the original signed thermal ensemble with $\beta=4\log N/K$, fixed $K>0$, and any real $m_N\to0$. At a fixed finite list $X$ of distinct spatial bonds in one slab let $d_P=2j_P+1$ be the dimension label of its electric representation of spin $j_P$. The index $P$ denotes the corresponding temporal plaquette. These labels commute and have a joint positive spectral probability in the electric transfer. Let $C_X$ denote the restriction of the Maxwell curl projection to the faces in $X$. Then
$$
      (d_P^2/\beta)_{P\in X}\ \xrightarrow{\rm law}                (|H_P|^2)_{P\in X},
$$
where the three real colors of $H$ are independent centered Gaussian vectors on $X$, each with covariance $I-C_X$. In particular the limiting single-bond law is one half of a chi-squared variable with three degrees of freedom. The same law holds for $4j_P(j_P+1)/\beta=(d_P^2-1)/\beta$.

**Identification by the two stiffnesses.** The joint weights are the positive one-bond representation projections of $K^{1/2}A^2K^{1/2}$ in the [physical pressure calculation](physical_running_pressure.md). A multiplier $e^{u_PY_P}$ on its original plaquette, $Y_P=\beta(1-\operatorname{tr}_{\bf2}U_P/2)$, is exactly the electric spectral multiplier $\lambda_d((1-u_P)\beta)/\lambda_d(\beta)$, where $\lambda_d(x)=2e^{-x}I_d(x)/x$. This positive ratio is at most $(1-u_P)^{-3/2}$ for $0\le u_P<1$. The [electric curvature estimate (4)](physical_plaquette_coefficient.md) bounds $\mathbb E\min(d,d^2/\beta)$ uniformly. Thus the probabilities of $d>R\sqrt\beta$ have upper limit at most $C/R^2$ as $N\to\infty$, and every finite joint family is tight after scaling.

In the integer Fourier formula
$$
 e^{-x}I_d(x)=(2\pi)^{-1}\int_{-\pi}^{\pi}
           e^{-x(1-\cos\theta)}\cos(d\theta)\,d\theta
$$
rescale $\theta=y/\sqrt\beta$. The integrable bound $e^{-c y^2}$ holds at $x=\beta$ and at $x=(1-u)\beta$ for fixed $u<1$. Gaussian Fourier integration therefore gives, locally uniformly for $d/\sqrt\beta$ in bounded sets,
$$
 \frac{\lambda_d((1-u)\beta)}{\lambda_d(\beta)}
    -(1-u)^{-3/2}\exp\!\left[-\frac{u d^2}{2(1-u)\beta}\right]\longrightarrow0.
$$
Compact uniformity follows also by taking any subsequence with converging scaled labels. The denominator after scaling is bounded below on each such compact set. Boundedness and tightness allow the product of these estimates to be used inside the positive joint expectation.

For $0<u_P<1/96$ put $t_P=u_P/(1-u_P)$. For any subsequential limit $r_P$ of $d_P^2/\beta$, the [original signed electric transform](signed_electric_plaquette_transform.md) now gives
$$
 \mathbb E e^{-\sum_P t_P r_P/2}
  =\prod_P(1-u_P)^{3/2}\det[I-C_X\operatorname{diag}(u_P)]^{-3/2}
  =\det[I+(I-C_X)\operatorname{diag}(t_P)]^{-3/2}.
$$
This is the Gaussian quadratic Laplace transform of the stated $H$. Uniqueness of Laplace transforms of positive measures on the nonnegative orthant applies on this open parameter cube: each argument separately is analytic on the right half-plane, so the identity extends to all positive arguments. This determines every subsequential law.

**Control of the accessible second representation moment.** At a single bond define $q_\beta(d)=5/2+\beta(\log\lambda_d)'(\beta)$. The original Bessel bound gives $q_\beta(d)\ge\beta(\sqrt{1+[(d+3/2)/\beta]^2}-1)\ge0$. At $d/\sqrt\beta\to h$, differentiation of the same Fourier integral gives
$$
 \beta(\log\lambda_d)'(\beta)
 =-1-\frac{\int\beta(1-\cos\theta)e^{-\beta(1-\cos\theta)}\cos(d\theta)\,d\theta}
               {\int e^{-\beta(1-\cos\theta)}\cos(d\theta)\,d\theta}
 \longrightarrow -\tfrac32+h^2/2 .
$$
The scaled numerator has majorant $C y^2 e^{-c y^2}$; its limiting ratio to the denominator is $(1-h^2)/2$. Consequently $q_\beta(d)$ converges in law to $1+|H_P|^2/2$. The actual mean trace defect and the derivative of one electric convolution yield
$$
 \mathbb E q_\beta(d)=5/2-\beta\langle1-\operatorname{tr}_{\bf2}U_P/2\rangle_{m_N}
       \longrightarrow 7/4=\mathbb E(1+|H_P|^2/2).
$$
The nonnegative variables $q_\beta(d)$ are therefore uniformly integrable. For any fixed $A>0$ the Bessel lower bound gives $d^2/\beta\le C_A q_\beta(d)$ on $d\le A\beta$, and $d\le C'_A q_\beta(d)$ on $d>A\beta$. The latter event has probability tending to zero. It follows that
$$
 \mathbb E[(d^2/\beta)\,1_{d\le A\beta}]\longrightarrow3/2,
 \qquad \mathbb E[d\,1_{d>A\beta}]\longrightarrow0 .
$$
These are bounds in the positive electric state of the original signed Wilson theory. An untruncated second moment above $A\beta$ would need a separate tail estimate.

**Exact endpoint of the tail question.** For the real left generators $X_i$ associated with $-i\sigma_i/2$, the group Laplacian $\sum_i X_i^2$ has eigenvalue $-j(j+1)$ and the coordinate $q=\operatorname{tr}_{\bf2}W/2$ obeys
$$
 \sum_i X_i^2 q=-3q/4,qquad \sum_i (X_i q)^2=(1-q^2)/4 .
$$
Differentiate the actual one-link convolution $k_\beta=e^{\beta(q-1)}$ twice. In the positive electric state this gives the exact identity
$$
 \mathbb E[(d^2-1)/\beta]
  =3\langle q\rangle_{m_N}-\beta\langle 1-q^2\rangle_{m_N}
  =3\langle q\rangle_{m_N}-2\langle Y_P\rangle_{m_N}
       +\beta^{-1}\langle Y_P^2\rangle_{m_N}.
$$
The two signed terms with at most one power of $Y_P$ converge to $3-3/2=3/2$. Thus untruncated second-moment convergence is equivalent to $\langle Y_P^2\rangle_{m_N}/\beta\to0$ in the *signed* original measure. In the narrower signed window the [two-sided absolute variation and exponential moment](rooted_plaquette_reflection.md) do establish this. At a general $m_N\to0$ a positive spatial-slice defect has uniform integrability, but this temporal plaquette spans two slices. The positive spectral transforms with $u>0$ suppress very high $d$ and alone cannot justify taking their second derivatives at $u=0$. For example a positive probability of $\beta/d_N^2$ at $d_N/\beta\to\infty$ would have vanishing first tail moment and nonvanishing rescaled second moment. This example concerns the logical scope of the transform; its occurrence in the original Wilson measure has not been established.
