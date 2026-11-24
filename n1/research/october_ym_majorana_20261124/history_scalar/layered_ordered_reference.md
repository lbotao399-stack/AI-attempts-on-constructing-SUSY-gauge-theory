# Sharp all-depth ordered-reference bound on layered noncommuting fields

OpenAI Codex, Wilson agent. Human operator Li Botao, 24 November 2026. Use the explicit increasing-coordinate shortest transport in the [original loop construction (8)](../../stage35_followup_20261124/compact/loop_reference_realization.md), defined on the representative of $\{z,-z\}$ with positive first nonzero component, with its reversed translate for the other displacement. All winding paths are included. For a single nonzero momentum coordinate $k$ put $h=2-2\cos k$ and take $b=3^j$. Then the orientation symbol for a plaquette containing this axis is exactly

$$
 K_{j,1\nu}(k,0,0,0)=\frac1{1+(23/24)(1-b^{-2})h},\qquad \nu>1. \tag{1}
$$

Its minimum is $[1+(23/6)(1-b^{-2})]^{-1}$, tending to $6/29$ as $j\to\infty$.

## Complete repeated covariance on the axis

For $q_l=(k+2\pi l)/b$ let $d(q)=2-2\cos q$. The complete finite trigonometric sum for $w_b$ in [the actual covariance (1)](../../stage35_followup_20261124/gauge/averaged_free_locality.md) gives $w_b(q_l)=h/[b^2d(q_l)]$ for $h>0$. Along any zero-coordinate axis $w_b(2\pi l/b)$ vanishes unless $l=0$, where it is one. Thus the four-dimensional alias sum reduces exactly to all $b$ longitudinal aliases. Its one-dimensional orthogonality identity $\sum_l w_b(q_l)=1$ gives $\sum_l d(q_l)^{-1}=b^2/h$. Writing $f(q)=1/d(q)$, direct differentiation gives $f''=6f^2-f$ and $(f^2)''=20f^3-4f^2$. Differentiating the finite sum in $k$, with each $q_l'=1/b$, yields

$$
\begin{aligned}
 \sum_l f(q_l)^2&=\frac{b^4}{h^2}-\frac{b^2(b^2-1)}{6h},\\
 \sum_l f(q_l)^3&=\frac{b^6}{h^3}-\frac{b^4(b^2-1)}{4h^2}
                +\frac{b^2(b^2-1)(b^2-4)}{120h}.
\end{aligned} \tag{2}
$$

The original physical propagator term is $h b^{-4}\sum_l f(q_l)^2$ for $\nu>1$, and $h^2 b^{-6}\sum_l f(q_l)^3$ in direction 1. Each injected soft contact at scale $d=3^s$, $0\le s<j$, contributes $d^{-2}$ for $\nu>1$ and $d^{-2}[1-(1-d^{-2})h/6]$ in direction 1 by (2). Performing the two finite geometric sums gives, with $t=b^{-2}$,

$$
\begin{aligned}
 h F_\nu&=1+\frac{23}{24}(1-t)h,\\
 h F_1&=1+\frac78(1-t)h+\frac{(1-t)(13t-1)}{96}h^2 .
\end{aligned} \tag{3}
$$

Only the longitudinal direction contributes to the denominator $\sum_\rho d_{-,\rho}F_\rho^{-1}d_{+,\rho}=hF_1^{-1}$. For $1<\mu<\nu$ the second orientation type is consequently

$$
 K_{j,\mu\nu}(k,0,0,0)=
 \frac{1+(7/8)(1-t)h+[(1-t)(13t-1)/96]h^2}
      {[1+(23/24)(1-t)h]^2}. \tag{4}
$$

Equation (1) follows for the planes containing direction 1. Both expressions equal one by continuation at $k=0$. In particular the denominator of (1) is $1+(23/27)h$ at $j=1$ and $1+(23/24)h$ at infinite depth. No noise or nonzero alias of the full covariance was discarded.

## Actual field and sharp comparison

In one periodic frame suppose $U_1=I$, and let the transverse links $U_\nu(x_1)$ depend only on $x_1$. At every slice suppose the transverse links commute with each other and with each of the three plaquette curvatures $f_{1\nu}(x_1)$. The curvatures at distinct slices may fail to commute even after transport to a common root. Every transverse plaquette is identity. In the prescribed path for a displacement with $z_1>0$ all longitudinal steps occur first and all transverse steps lie at the endpoint slice; there they centralize the endpoint curvature. For $z_1<0$ the reversed route takes all transverse steps at the base, where their common adjoint cancels upon cycling the trace against the base curvature. For $z_1=0$ the same-slice commutation applies. Consequently for every term one has the exact equality

$$
 \operatorname{Tr}\big[f_{1\nu}(x_1)P_{x,z}f_{1\nu}(x_1+z_1)P_{x,z}^{-1}\big]
 =\operatorname{Tr}\big[f_{1\nu}(x_1)f_{1\nu}(x_1+z_1)\big]. \tag{5}
$$

Summing the transverse displacements with their actual coefficients selects zero transverse momentum, including on a quotient torus by absolute convergence. Parseval for the periodic one-dimensional Hermitian matrix fields and (1) give the lower bound on the curvature quadratic term by its ultralocal value times $m_j=[1+(23/6)(1-3^{-2j})]^{-1}$. At every plaquette the quartic term is nonnegative and $0<m_j\le1$. The original Wilson identity $2(1-w^2)+2(1-w)^2=4(1-w)$ then proves

$$
 S_j(U)\ge m_j S_W(U)\ge(6/29)S_W(U). \tag{6}
$$

For a noncommuting example take $U_2(1)=\exp(i\pi\sigma_1/2)$, $U_2(4)=\exp(i\pi\sigma_2/2)$, every other link identity, on a longitudinal period of at least six. Here $U_2(1)$ and $U_2(4)$ are assigned on their whole transverse slices. Two corresponding based plaquettes transported along the identity longitudinal links have holonomies $i\sigma_1,i\sigma_2$ and fail to commute. The hypotheses of (5) hold, and these plaquettes have maximal adjoint defect.

The constant $m_j$ is sharp over this class at each depth. Choose an even longitudinal period and $U_2(s)=\exp[i(-1)^s\theta\sigma_3/2]$, all other links identity. Then $w_{12}(s)=\cos\theta$ and $f_{12}(s)=-2(-1)^s\sin\theta\,\sigma_3$ has exactly momentum $\pi$. For $0<\theta<\pi$,

$$
 \frac{S_j(U)}{S_W(U)}
 =\frac{m_j(1+\cos\theta)+(1-\cos\theta)}2,
 \qquad\lim_{\theta\downarrow0}\frac{S_j(U)}{S_W(U)}=m_j .
$$

This comparison controls the restored scalar $S_j$ for the specified layered family. The independent complete-history coercivity proof addresses every gauge configuration by estimating the original physical factors before integrating the finer levels.

## An improved full-dimensional free lower bound

At every $j\ge1$ the last soft contact contributes exactly one to each $F_\mu(k)$. Every summand is nonnegative on real momenta. The global upper bounds for the original propagator and all earlier contacts in the actual covariance give, with $d=\widehat\Delta(k)\in(0,16]$,

$$
 F_\mu\ge1,\qquad F_\mu\le 1/d+9/8,
 \qquad K_{j,\mu\nu}\ge\frac{\min_\rho F_\rho}{d(1/d+9/8)^2} .
$$

For $1\le d\le16$, $d/(1+9d/8)^2$ decreases on this interval, so $K_{j,\mu\nu}\ge16/361$. For $0<d\le1$ each principal $|k_\rho|\le\pi/3$. On the physical alias every averaging amplitude has modulus at least $3/\pi$, by monotonicity of $\sin x/x$ on $[0,\pi/6]$; also $d\ge(3/\pi)^2|k|^2$ and $b^2\widehat\Delta(k/b)\le|k|^2$. The single physical covariance summand therefore gives $d\min F_\rho\ge(3/\pi)^{12}$. Combining these estimates gives $K_{j,\mu\nu}\ge(3/\pi)^{12}(8/17)^2>16/361$. The strict numerical inequality already follows from $\pi<22/7$ and $361\cdot4\cdot21^{12}>17^2\cdot22^{12}$. The zero-momentum value and $K_0$ are one. Thus on the full real four-torus, including all depths,

$$
                       K_{j,\mu\nu}(k)\ge 16/361 .
$$

In particular when the transported curvature lies in a parallel Cartan line of flat Weyl connection, the physical quadratic form on that line is the free multiplier on the correspondingly periodic or antiperiodic shifted grid, and $S_j\ge(16/361)S_W$ on every such field. The free lower bound alone does not imply that inequality on arbitrary curved covariant translations.
