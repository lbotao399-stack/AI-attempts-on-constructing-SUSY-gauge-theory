# Measuring the fine index law with positive terminal source strengths

Issue #305, adjoint overlap C14. Li Botao (operator), OpenAI Codex (derivation). Main input `0af958e29b4e44f5f0eec24c434706864b44e8c8`. Keep both chiralities, the original massless fine action and the thermal spin seam. Split the terminal projector into its two chiral pullbacks $P_\pm=Q_b^T(1\pm\mathrm{chir})Q_b/2$, each of rank $6\cdot32^4$. At one field let $F_U(u,v)$ be the original finite-rank Pfaffian with separate chiral strengths $u/(1-u),v/(1-v)$ and contact factors $(1-u)^{\operatorname{rank}(P_+)/2}(1-v)^{\operatorname{rank}(P_-)/2}$. Precisely the perturbed matrix is $C[D+uP_+/(1-u)+vP_-/(1-v)]$. Multilinearity and skew rank extend the product to a polynomial in $u,v$ including at one. Write $F_N(u,v)$ for its integral against the original gauge measure. On the diagonal this is [the complete source polynomial](terminal_quadratic_response.md). The following identity includes every saturation sector:
$$
 F_U(xe^{s/2},xe^{-s/2})=e^{s\nu/4}F_U(x,x),                         \tag{1}
$$
where $\nu$ is the index and $x>0$. It holds for complex $s$. At $x=x_b=2/(b+1)$ the ratio $F_N(xe^{s/2},xe^{-s/2})/F_N(x,x)$ is the moment generating function of the **fine index divided by four under the physical terminal law**. The scalar relating the diagonal polynomial to the original physical top word cancels.

### Fixed-field factorization

Let $H_\pm$ be the images under $Q_b$ of the positive and negative chiral fine kernels, of complex dimensions $d_\pm$ when $Q_b$ detects the whole kernel. If it misses a null vector, the source Pfaffian is zero for every strength, because the undetected vector remains in the kernel of the perturbed fine operator. On detected fields let $H=H_+\oplus H_-$, let $\Pi_0$ project onto the fine kernel, and use $K$, the compression of $Q_b[D^+-(1-\Pi_0)]Q_b^T$ to $H^\perp$ in [the saturated source formula](terminal_quadratic_response.md). It is skew-Hermitian, exchanges the two chiral spaces and commutes with the quaternionic structure. Write its off-diagonal block from negative to positive as $K_{+-}$. At all real $0<u,v<1$,
$$
\begin{aligned}
 F_U(u,v)&=
 \sqrt{|\det' D|}\,\sqrt{\det_H(Q_b\Pi_0Q_b^T)}
 \ u^{d_+/2}v^{d_-/2}\,
 \det(1+uv K_{+-}^*K_{+-})^{1/2}.
\end{aligned}                                                        \tag{2}
$$

To verify this with a finite kernel, regularize $D$ by $D+\epsilon1$. Sylvester's determinant identity gives a terminal factor $\det[1+T^{1/2}Q_b(D+\epsilon1)^{-1}Q_b^T T^{1/2}]$, where $T$ acts by the respective positive insertion strengths on the two chiral spaces. Both $H$ and $H^\perp$ reduce $T$. On $H$ the coefficient of $\epsilon^{-1}$ is positive definite, $T^{1/2}Q_b\Pi_0Q_b^TT^{1/2}$. Its determinant contributes the determinant of $Q_b\Pi_0Q_b^T$ times the determinant of $T|_H$. Its inverse tends to zero, eliminating the bounded off-diagonal blocks from the remaining Schur complement. On $H^\perp$ the finite block tends to $1+T+T^{1/2}KT^{1/2}$. Take out $1+T$ by congruence. On the two chiral spaces $(T/(1+T))^{1/2}$ acts by $\sqrt u,\sqrt v$. The residual matrix has diagonal blocks one and off-diagonal blocks $\sqrt{uv}K_{+-}$ and $-\sqrt{uv}K_{+-}^*$. Its determinant is the positive determinant in (2). The fine $\epsilon$ powers cancel the singular powers on $H$. Taking the physical Pfaffian square root by positive accretive continuation and restoring the contact factors gives exactly (2).

Each nonzero eigenvalue of $K_{+-}^*K_{+-}$ has even complex multiplicity: its eigenspace is preserved by the antiunitary of square $-1$. The determinant square root is thus a polynomial in $uv$ with nonnegative coefficients. The powers $d_\pm/2$ are integers for the same reason. Since $d_+-d_-=\nu$, replacing $(u,v)$ by $(xe^{s/2},xe^{-s/2})$ gives (1), first on an open real set and then by the polynomial identity. This also recovers the [November-based axial source selection with the original contacts](axial_block_contacts.md). In particular, at $u=0$ or $v=0$ the surviving polynomial is exactly the purely chiral source, while at unequal strictly positive strengths this calculation retains opposite-chirality pairs.

### Finite reconstruction and the missing normalization

Put $J=6\cdot32^4/4$. On positive top weight $|\nu|/4\le J$, since its chiral kernel injects into the corresponding terminal space. The [untwisted adjoint index theorem](nonabelian_center_index.md) gives $\nu\in4\mathbb Z$ on the full admitted field space. At $x=x_b$ write $p_h$ for the physical probability of $\nu/4=h$ for integers $-J\le h\le J$. For any $2J+1$ distinct fixed positive real numbers $t_m$ in $[1,2]$, the original positive source integrals determine every $p_h$:
$$
 t_m^J\frac{F_N(x_b\sqrt{t_m},x_b/\sqrt{t_m})}{F_N(x_b,x_b)}
   =\sum_{\substack{-J\le h\le J\\\mathrm{index\ sectors}}}
        p_h t_m^{J+h}.                                                 \tag{3}
$$
All strengths lie below one at sufficiently fine cutoffs. Polynomial interpolation at the fixed nodes gives a linear extraction of the sector probabilities with an error bound equal to the relevant row sum of the absolute inverse Vandermonde coefficients times the largest error in the left side. This constant may be extremely large but is independent of the cutoff. Alternatively at the $(2J+1)$ roots of unity the quotient in (1) is the characteristic function and the exact inverse discrete Fourier transform has row absolute sum one. Both extractions integrate the same finite terminal polynomial. The real-node identity requires positive source strengths only.

The [complete chiral saturation estimates](full_chiral_saturation.md) imply at the running coupling
$$
 \min_{-J\le h\le J}p_h\ \ge\ \exp[-C V\beta^{-1/40}]
$$
eventually. For $h\ne0$ the complete diagonal polynomial in that sector dominates the undivided, physically scaled chiral term of degree $2|h|$ belonging to its own sign. For $h=0$ it dominates the full vacuum density; divide these lower estimates by the full diagonal pressure upper bound. This gives a lower probability for *every* allowed fine index under the same physical terminal-source law. In particular all index characters are distinguishable on this law at every sufficiently fine cutoff. For the $(2J+1)$ functions $h\mapsto e^{2\pi i m h/(2J+1)}$, $0\le m\le2J$, their physical Gram matrix is the finite Fourier conjugation of $\operatorname{diag}((2J+1)p_h)$, as follows by orthogonality.

Finally let $F_N^{(0)}(x,x)$ denote the original integral restricted to zero fine index. Finite polynomial identities give
$$
 \frac{F_N(x_b,x_b)}{Z_0}
   =\frac{F_N^{(0)}(x_b,x_b)}{Z_0}\,\frac1{p_0}.
$$
The two factors are at least one. Thus the uniform fixed-resolution C14 ratio is equivalent to a cutoff-independent positive lower bound for $p_0$ together with a uniform bound for the zero-index ratio. The second factorization (2) retains accidental paired zero modes of index zero. Equivalently for the latter ratio one can apply the [two-positive-strength test](running_two_source_ratio.md) solely to $F_N^{(0)}$: its constant term is $Z_0$, and its even coefficients remain nonnegative. This requires a fixed $0<\lambda\le1/2$ with limit superior of $F_N^{(0)}(2\lambda x_b,2\lambda x_b)/F_N^{(0)}(\lambda x_b,\lambda x_b)$ strictly below four. Neither of these two uniform assertions follows from the bulk pressure lower bound above.
