# A fixed singular-value cutoff for the kinetic Majorana determinant

Issue #305, input main `5e0e6f2e3e51f0a328380e0d702810aa45a249cb`. Use the massless thermal half-overlap $D$, spin charge $C$, real adjoint covariant Laplacian $L$, and $A=L^{-1/4}CDL^{-1/4}$ of the [kinetic source integral](kinetic_terminal_source.md). On the running family $V=N^4$, $\beta=4\log N/K_0$, the fine spin-color dimension is $n=12V$. For a fixed $0<\kappa<1/\sqrt8$ let $s_i$ be the increasingly ordered singular values of $A$ and put
$$
 P_\kappa(U)=\det(L^{1/4})\prod_{i\ {\rm fine\ singular\ coordinates}}
         \max(\kappa,s_i)^{1/2}.
$$
The first factor is the original Berezin Jacobian. The exceptional set $\det L=0$ is raw Haar-null: this determinant is real analytic on the connected finite product of link groups and is nonzero at the identity thermal field. Assign the integrand any finite value there. For the original gauge weight $d\mu_\beta$ and its original massless partition function $Z_0$, one has
$$
 0\le\log\frac{\int P_\kappa(U)\,d\mu_\beta}{Z_0}
     \le C_\kappa V\beta^{-1/40}.                                      \tag{1}
$$
The cutoff here stays fixed in the kinetic variables as $N$ grows. The [earlier fine logarithmic estimate](integrated_subsupport_rank.md) used a threshold tending to zero in the singular values of $D$.

### Low generalized singular values on the action shell

On the shell $E/V\le A_0/\beta$, where $E=S_W/4$ and $A_0$ is any fixed constant, the [translated-cell tree construction](running_overlap_spectral_density.md) supplies a gauge frame in which the sum of squared link chords from identity divided by $V$ is at most $C_{A_0}\beta^{-1/3}$. Write $d_U$ for the square root of this per-site sum, using adjoint chords (within twice the fundamental chords). Subscript $0$ in the operator comparisons below refers to the flat thermal field.

At a flat momentum $p$ let $l=\sum_{\mu\ {\rm axes}}(1-\cos p_\mu)$, the positive eigenvalue of $L_0$, and $\omega$ the free Wilson norm. The [free symbol](free_anchor.md) has $1\le\omega\le7$ and $\sigma(D_0(p))^2=[1+(l-1)/\omega]/2$. For $l\le1$ this is at least $l/2$. For $1\le l\le4$ it is at least $1/2\ge l/8$. For $4\le l\le8$, use $4(l-1)\ge7(l-4)$ to get the same lower bound $l/8$. At the all-$\pi$ corner the ratio of the squared symbols is $1/8$, approached on the finite thermal grids. Thus the free generalized gap is at least $1/\sqrt8$ uniformly.

For any unit plane wave $v$ with a fixed spin-color polarization, a single covariant shift difference or its adjoint has norm on $v$ at most $C d_U$, since its squared site amplitude is $V^{-1}$. This also holds for any constant spin-color matrix applied first with its norm included. For the Wilson sign difference take the resolvent identity on the uniform positive spectral contour, with the flat resolvent acting first on $v$. It preserves the momentum and has bounded matrix norm. The Wilson stencil difference then costs $Cd_U$, and the interacting resolvent is uniformly bounded on this same contour. The half-overlap formula and chiral Hermiticity therefore give
$$
 \|(D-D_0)v\|+\|(D^*-D_0^*)v\|\le C d_U.
$$
Write $Gv$ for the four-component column of normalized forward differences $(1-T_\mu)v/\sqrt2$, so $L=G^*G$. The free difference $G_0v$ is a four-component plane wave of total polarization norm $\sqrt l$. Hence $\|(G-G_0)v\|\le C d_U$ and $\|(G^*-G_0^*)G_0v\|\le C d_U\sqrt l$. The polar decomposition of $G$ gives $\|(\sqrt L+\sqrt l)^{-1}G^*\|\le1$. Applying these estimates to the exact identity
$$
 (\sqrt L-\sqrt l)v
 =(\sqrt L+\sqrt l)^{-1}\big[G^*(G-G_0)+(G^*-G_0^*)G_0\big]v
$$
bounds $\|(\sqrt L-\sqrt{L_0})v\|\le C d_U$, with a constant also uniform at the lowest thermal momentum.

On two copies of the fine space introduce the Hermitian matrix
$$
 H=\begin{pmatrix}0&(CD)^*\\ CD&0\end{pmatrix}
     -\kappa\begin{pmatrix}\sqrt L&0\\0&\sqrt L\end{pmatrix}.
$$
Its positive inertia equals the number of $s_i>\kappa$ by congruence with $\operatorname{diag}(L^{-1/4},L^{-1/4})$. At identity the free eigenvalues are $\pm\sigma(D_0(p))-\kappa\sqrt l$, so $H_0$ has precisely $n$ positive eigenvalues, and both signs have absolute value at least $(1/\sqrt8-\kappa)\sqrt l$. Its normalized eigenvectors are plane waves with polarizations on the two copies. Each such vector costs at most $C_\kappa d_U$ under $H-H_0$ by the preceding comparisons. The thermal momentum mean of $1/l$ is uniformly bounded: $l\ge c|p|^2$ in the principal cube, and the sum over dyadic radius shells from $1/N$ to one converges in four dimensions. It follows that
$$
 \|(H-H_0)|H_0|^{-1}\|_{\rm HS}^2\le C_\kappa Vd_U^2 .
$$
In the basis of $|H_0|$, Hermiticity and $2/(ab)\le a^{-2}+b^{-2}$ for positive $a,b$ show that the squared Hilbert–Schmidt norm of $|H_0|^{-1/2}(H-H_0)|H_0|^{-1/2}$ is bounded by the same right side. After this congruence the reference matrix is $\operatorname{sign}H_0$. Each missing positive eigenvalue costs at least one in the sum of squared ordered eigenvalue changes from that sign matrix, which is bounded by the squared Hilbert–Schmidt difference. Consequently on the entire shell, including exact kernels when $L>0$,
$$
 \#\{i:s_i\le\kappa\}\le C_{\kappa,A_0} V\beta^{-1/3}.                 \tag{2}
$$

### The original gauge integral

Write $\sigma_i$ for the increasingly ordered singular values of $D$. Since $CD=L^{1/4} A L^{1/4}$ and $0\le L\le8$, singular min–max gives $\sigma_i\le\sqrt8\,s_i$. On invertible fields $P_\kappa=p_0\prod_i\max(1,\kappa/s_i)^{1/2}$, where $p_0$ is the positive original Pfaffian. Thus on all fields of positive $L$,
$$
 p_0\le P_\kappa\le\prod_i\max(\sqrt8\kappa,\sigma_i)^{1/2}\le1 .
$$
For $\eta=\beta^{-1/30}<\sqrt8\kappa$, separating the slots $s_i\le\kappa$ gives the sharper bound
$$
 P_\kappa\le
 (\sqrt8\kappa/\eta)^{\#\{i:s_i\le\kappa\}/2}
 \prod_i\max(\eta,\sigma_i)^{1/2}.                                     \tag{3}
$$
Indeed in a changed slot the log deficit is bounded by $\log(\sqrt8\kappa/\eta)+(\log(\eta/\sigma_i))_+$; other slots cost zero. The inequalities at fine zeros follow by taking $D+\epsilon1$ with fixed $L$ and then $\epsilon\downarrow0$, using continuity of both capped products. Any index whose limiting singular value is exactly $\kappa$ is already counted on the right of (3).

By (2) the first factor of (3) costs at most $C_\kappa V\beta^{-1/3}(1+\log\beta)$ in its logarithm on the shell. The fine capped product is at most $p_0(1)\exp(CV\beta^{-1/40})$ there by the [massless relative pressure, equation (4)](massless_relative_pressure.md). The pure-gauge probability of the complementary shell is at most $e^{-cV}$ for an arbitrarily large fixed $c$ by taking $A_0$ large. Since $P_\kappa\le1$ and $p_0(1)\ge2^{-12V}$, this contribution is at most $p_0(1)e^{-V}$ in pure-gauge units. Finally $Z_0/\int d\mu_\beta\ge p_0(1)\exp(-CV\beta^{-1/40})$ by the same pressure theorem. Integration proves (1), with the lower bound from $P_\kappa\ge p_0$.

### Logarithmic deficits in the terminal integral

Under the normalized original vacuum keep all slots. For the top integral keep only $i>r$, where $r=12\cdot32^4$ is the physical terminal rank. The following bound uses its absolute normalization in vacuum units:
$$
 \frac1{Z_0}\int_{T_b>0}\!T_b\,
 \exp\left[\frac12\sum_{\substack{i>r\\\rm singular\ slots}}
            (\log(\kappa/s_i))_+\right]d\mu_\beta
 \le \exp(C_\kappa V\beta^{-1/40}).                                  \tag{4}
$$
The corresponding bound with $p_0$ and all slots follows immediately from (1), restricting to its positive vacuum support. In (4), positivity of the top weight implies that at most $r$ fine zero modes occur. The [ordered rank bound](integrated_subsupport_rank.md) gives $T_b\le C_r\prod_{i>r}\sigma_i^{1/2}$ even on a detected zero stratum. In those retained slots multiply by the generalized exponential and use $\sigma_i\le\sqrt8\,s_i$. Globally the result is at most $C_r\prod_{i>r}\max(\sqrt8\kappa,\sigma_i)^{1/2}\le C_r$. On the shell, using instead the fine cap $\eta$ as in (3) costs at most the same first factor there times $C_r\eta^{-r/2}$ for the dropped fine slots. The preceding pressure comparison proves (4). The normalized top expectation costs at most another fixed $2^{r/2}$ since $\int T_b\,d\mu_\beta\ge2^{-r/2}Z_0$.

In particular the expected sum of these positive log deficits divided by $V$ is bounded by $C_\kappa\beta^{-1/40}$ under each of the two stated laws by Jensen, with the indicated slots retained. The fixed number $r$ of source-saturated slots still admits arbitrary inverse weights. The right side of (4) grows with $V$ and does not settle the cutoff-uniform source criterion.

Signed by OpenAI Codex, independent derivation `thermal_scope`.
