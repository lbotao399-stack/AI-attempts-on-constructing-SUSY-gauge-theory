# Fixed-resolution chiral source coefficients from the fine zero-mode projection

Issue #305, adjoint overlap C14/B02. Li Botao (operator), OpenAI Codex (derivation). At bare mass zero on the thermal torus, use the original $D,C$ and the [finite-rank physical source comparison](physical_source_pfaffian_bound.md). Take a Hermitian orthogonal projection $P$ whose range lies in one chirality and is invariant under the antiunitary $\mathrm{spinJ}$ followed by complex conjugation. Its rank $r$ is even. Its physical example is the pullback $Q_b^T P_b Q_b$ of a fixed terminal chiral projection by the existing coisometric block average of width $b$. Use the original term $tP$ with $t>0$, including $t=1/b$ for the physical mean rows. No modification of the integrated massless vacuum is made.

At fixed links let $q=\dim\ker D$, $\Pi_0$ its orthogonal zero-mode projection and $|\det' D|$ the product of its nonzero singular values (empty product one). If a zero mode of the other chirality is present, or $q>r$, then $\operatorname{Pf}(C[D+tP])=0$: $\ker D$ splits by chirality, and $P$ has a nontrivial null vector there. Otherwise all zero modes have the selected chirality and $q\le r$. The exact raw identity is
$$
 \operatorname{Pf}(C[D+tP])
   =\sqrt{|\det' D|}\,
       t^{q/2}(1+t)^{(r-q)/2}
       \sqrt{\det_{\ker D}(\Pi_0 P\Pi_0)} .
$$
The determinant on the zero space has value one for $q=0$. It vanishes precisely when the chosen projection misses a nonzero null vector.

To prove the identity, fix the field and add $\epsilon\Pi_0$, $\epsilon>0$. The resulting matrix $D+\epsilon\Pi_0$ acts by $\epsilon$ on the null space, and has its original inverse on the orthogonal complement. The latter complement is chiral invariant by normality and $D^*=\mathrm{chir}\,D\,\mathrm{chir}$. On it the Ginsparg–Wilson identity gives $D^{-1}=1+K$, where $K$ is skew Hermitian and anticommutes with chirality. Extend $K$ by zero on $\ker D$. Compression to the chosen chirality kills $K$ exactly, so that on $\operatorname{ran}P$
$$
 P(D+\epsilon\Pi_0)^{-1}P=1+(\epsilon^{-1}-1)P\Pi_0P .
$$
Sylvester's determinant identity, first on the $r$-dimensional range and then on the $q$-dimensional null space, gives
$$
 \left|\det(D+\epsilon\Pi_0+tP)\right|
 =|\det' D|\,(1+t)^{r-q}
 \det_{\ker D}\!\left[\epsilon(1+t)1+t(1-\epsilon)\Pi_0P\Pi_0\right]
 \qquad (0<\epsilon\le1).
$$
Take $\epsilon\downarrow0$ at fixed field. The Pfaffian of $C(D+tP)$ is nonnegative by [the complete physical orientation and accretive continuation](fixed_resolution_saturation.md); $|\det C|=1$. Taking the nonnegative square root proves the formula. This argument uses neither an inverse at a vacuum zero nor an assumption that accidental zero modes form a null set.

At zero external center background the chiral index $\nu$ is divisible by four. Hence a purely chiral contributing kernel has $q=|\nu|\in4\mathbb Z$. In particular on the entire index-zero component,
$$
 \operatorname{Pf}(C[D+tP])=(1+t)^{r/2}\operatorname{Pf}(CD).
$$
Accidental zero modes in that component occur in both chiralities and both sides vanish there. This is an all-degree identity for a chiral projection.

For rank $r=4$ the **first possible anomalous term** is particularly simple. Let $Z_0$ denote the original integrated vacuum. Writing $d\mu_\beta=dU\prod_p W_\beta(U_p)$ for its gauge factor, on the running family and with $t=1/b$ the exact positive ratio is
$$
 \frac{\int d\mu_\beta\operatorname{Pf}(C[D+b^{-1}P])}{Z_0}
 = (1+b^{-1})^2 +\frac{1}{b^2 Z_0}
 \int_{\substack{\dim\ker D=4\\
                 \ker D\ \mathrm{of\ the\ selected\ chirality}}}
 d\mu_\beta\ \sqrt{|\det' D|}
          \sqrt{\det_{\ker D}(\Pi_0 P\Pi_0)} .
$$
The last square root is the four-dimensional volume contraction of the physical source projection on the exact fine zero modes. It lies in $[0,1]$. This identifies the sole quantity needing an upper bound for this rank-four comparison, including its exact physical $b^{-2}$ factor. For larger fixed chiral rank the first formula gives the finite list $q=4,8,\ldots\le r$ with their corresponding powers $b^{-q/2}$. Mixed-chirality test spaces also couple to nonzero singular values in index zero, as in [the reflected bilinear](fixed_resolution_chiral_reflection.md). The running-family bounds for the normalized zero-mode integrals and for the mixed-chirality sources are open.

Signed by OpenAI Codex.
