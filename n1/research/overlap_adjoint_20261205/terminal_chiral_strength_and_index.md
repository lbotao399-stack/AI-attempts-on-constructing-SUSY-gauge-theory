# Separating the index from paired low modes in the physical source ratio

Issue #305, C14/C18, input `0af958e29b4e44f5f0eec24c434706864b44e8c8`. Li Botao, operator. OpenAI Codex, calculation. At block width $b$ and terminal rank $r=12\cdot32^4$, resolve the existing physical block rows $Q_b$ into their positive and negative terminal chirality spaces of dimension $r/2$. Let $P_+,P_-$ be their fine pullback projections. For $0<x_+,x_-<1$, use the two original contact-subtracted perturbations $t_\pm=x_\pm/(1-x_\pm)$. The conditional polynomial before gauge integration is
$$
 F_U(x_+,x_-)=(1-x_+)^{r/4}(1-x_-)^{r/4}
       \operatorname{Pf}\bigl(C[D+t_+P_++t_-P_-]\bigr).
$$
At equal strengths it is exactly [the original polynomial](terminal_quadratic_response.md). The exponents cancel its two possible projection degrees, so it extends polynomially in both variables. Write $F_N$ for its integral against the unchanged thermal gauge weight and $\mathbb P_x$ for the gauge probability proportional to $F_U(x,x)$ at $x>0$. The physical top probability is $\mathbb P_{x_b}$ with $x_b=2/(b+1)$. If $\nu=\operatorname{Tr}[\mathrm{chir}(1-D)]$ is the original index, then for all real $s$,
$$
 \frac{F_N(xe^s,xe^{-s})}{F_N(x,x)}
       =\mathbb E_x e^{s\nu/2}.                                     \tag{1}
$$
The comparison uses strictly positive strengths within the original rational parametrization when $xe^{|s|}<1$; elsewhere the finite polynomial supplies the continuation. The fine gauge field and the massless overlap are identical on both sides.

## Proof at fields with exact kernels

Let $d_+,d_-$ be the dimensions of the two fine chiral kernels, $d=d_++d_-$ and $H=Q_b\ker D$. A null vector killed by $Q_b$ makes the entire polynomial zero. Otherwise $Q_b$ is injective on the kernel. The spaces $H_\pm$ in its chiral decomposition then have dimensions $d_\pm$. Denote by $\Pi_0$ the fine kernel projection and by $K$ the compression to $H^\perp$ of $Q_b[D^+-(1-\Pi_0)]Q_b^*$, with $D^+$ the inverse on the orthogonal complement of its kernel and zero there. For real positive strengths the exact result is
$$
 F_U(x_+,x_-)=
 \left(\prod_{\substack{\sigma>0\\{\rm positive\ singular\ modes}}}\sigma^{1/2}\right)
 \det_H(Q_b\Pi_0Q_b^*)^{1/2} x_+^{d_+/2}x_-^{d_-/2}
 \prod_{\substack{\omega>0\\{\rm distinct\ positive\ frequencies\ of}\ K}}
 (1+x_+x_-\omega^2)^{\operatorname{mult}(i\omega)/2}.                \tag{2}
$$
Use $D+\epsilon 1$ in the determinant lemma and let $T$ act as $t_\pm$ on each terminal chirality. In the terminal determinant the singular block of $1+T^{1/2}Q_b(D+\epsilon 1)^{-1}Q_b^*T^{1/2}$ is $\epsilon^{-1}T_H^{1/2}(Q_b\Pi_0Q_b^*)|_H T_H^{1/2}$ plus a bounded term. Its off-diagonal blocks in $H\oplus H^\perp$ stay bounded since $T$ preserves both subspaces. The finite compression on $H^\perp$ tends to $1+T+T^{1/2}K T^{1/2}$. Taking the leading block determinant cancels the fine zero factor $\epsilon^d$ in the determinant. Its square root has the orientation fixed by accretivity along the positive source path, as in the [thermal four-row identity](chiral_terminal_zero_modes.md).

Factor $1+T$ out of the finite block by congruence. The residual skew term is $X^{1/2}KX^{1/2}$ with $X$ acting by $x_\pm$. The Ginsparg–Wilson identity makes $K$ skew Hermitian and chirality reversing; thus $X^{1/2}KX^{1/2}=\sqrt{x_+x_-}\,K$. The $1+T$ factors from $H^\perp$, the pole factors $t_\pm^{d_\pm/2}$ and the contact prefactors together give exactly $x_+^{d_+/2}x_-^{d_-/2}$. The quaternionic symmetry gives even multiplicity to each $i\omega$, and chirality pairs opposite frequencies. This proves (2). The kernel dimensions are even, their difference is $\nu$, and the [all-field index theorem](nonabelian_center_index.md) gives $4\mid\nu$. All coefficients in (2) are nonnegative. Equation (1) follows field by field and by integration. No generic-invertibility assumption on the index-zero component is needed.

## An exact test with two distinct failure mechanisms

Let $q=\nu/4$, an integer with $|q|\le r/8$ on every field of positive source density since $d_\pm\le r/2$. The second derivative with respect to $s$ at zero of the left-hand side of (1), divided by four, equals $\mathbb E_x q^2$. Writing $F_{N,0}$ for the integral restricted to $q=0$ gives
$$
 \frac{F_N(x,x)}{Z_0}
 =\frac{F_{N,0}(x,x)}{Z_0}\,\frac1{\mathbb P_x(q=0)}.              \tag{3}
$$
Here $Z_0=F_{N,0}(0,0)>0$ is the original vacuum. The neutral integral contains all its paired near-zero modes and its possible saturated paired exact kernels. It is accessible without a zero-mode inverse: analytic continuation of (1) gives the coefficient of order zero in $F_N(x e^{i\theta/2},x e^{-i\theta/2})$, a Fourier polynomial in $e^{i\theta}$ with frequencies $q$. The equal-weight average on any grid of more than $2\lfloor r/8\rfloor$ equally spaced angles extracts that coefficient exactly. Direct integration on the index-zero event uses a positive measure.

A uniform bound on the complete fixed-resolution ratio is equivalent to the existence of a common $0<\lambda\le1/2$ and $\delta>0$ such that for all sufficiently large cutoffs, at $x=\lambda x_b$,
$$
 \mathbb E_x q^2\le 1-\delta,\qquad
 \frac{F_{N,0}(2x,2x)}{F_{N,0}(x,x)}\le4-\delta .                   \tag{4}
$$
Indeed the first inequality gives $\mathbb P_x(q=0)\ge\delta$. In the neutral radial polynomial the powers are $x^{2j}$, $j\ge0$, and all coefficients are positive or zero. Hence the second ratio is at least $4-3Z_0/F_{N,0}(x,x)$. Equation (3) bounds $F_N(x,x)/Z_0$ by $3/\delta^2$. The degree in $x$ is at most $r/2$, so positivity bounds $F_N(x_b,x_b)/Z_0$ by $3\lambda^{-r/2}/\delta^2$. All finitely omitted periods have a positive vacuum.

Conversely let $H=\sup_N F_N(x_b,x_b)/Z_0<\infty$. Formula (2) shows that every term on $q\ne0$ contains at least $2|q|$ powers of the common strength. Hence $\mathbb E_{\lambda x_b}q^2\le (r/8)^2\lambda^2 H$. The neutral ratio is at most $1+4\lambda^2(H-1)$ by its nonnegative coefficients. Choosing one sufficiently small fixed $\lambda$ proves both margins. Equations (1)–(4) separate a measurable index fluctuation from a neutral low-mode response. Establishing both margins on the running family remains open.

Signed by OpenAI Codex.
