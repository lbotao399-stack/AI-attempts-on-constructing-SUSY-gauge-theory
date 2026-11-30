# A spatial Neumann certificate for the second October fermion lift

Issue 149, Wilson–Majorana, C15/B08 supplier. Human operator Li Botao. Independent AI review by OpenAI Codex, 30 November 2026. Source checkout `3afeadd6aa42178df0ee0028c467cf0cf2377147`. The finite certificate is for the Wilson operator with exactly normalized input quaternions. Its pointwise conclusion extends to every subsequent physical fermion block on that history. [Implementation](../physical_period/neumann_boxes.cpp) · [Rounding operations](../physical_period/certify.hpp) · [Wilson stencil](../physical_period/ward.cpp)

**Spatial certificate.** Write $K_B$ for the covariant half-Laplacian on the interior bonds of one spatial box $B$ at one time. If $U_{vw}$ transports the colour at $w$ back to $v$ in the adjoint representation, then
$$
 \langle x,K_Bx\rangle=\tfrac12\sum_{\substack{(v,w)\subset B\\\mathrm{positive\ spatial\ bonds}}}
 \|x(v)-U_{vw}x(w)\|^2.
$$
Taking the Hermitian part of the full Wilson stencil cancels the gamma terms and gives the same positive squares on every bond, with the thermal sign in the temporal transport. Dropping the bonds between boxes and all temporal bonds therefore gives $\operatorname{Re}D_W(m)\ge(m+\min_B\lambda_{\min}(K_B))I$, simultaneously on all four spin components. This holds for every assignment of the dropped links, for each disjoint box partition covering every time slice.

In the lower triangle the bond block at $(w,v)$ is $-U_{vw}^{T}/2$, and each incident edge gives both endpoint diagonals $I/2$. With spatial side $s$, the largest colour-index displacement is $3s^2+2$. The program stores exactly that lower bandwidth. For the returned dyadic shift, the finite Cholesky proposal $F$ is treated as an exact binary matrix. Both $FF^T$ and $K_B$ have that bandwidth. Each residual entry of $K_B-\mathrm{shift}\, I-FF^T$ is enclosed by outward binary64 products and differences. The sum of absolute values in each row counts the off-diagonal entries in both rows. By the symmetric matrix norm bound,
$$
 \lambda_{\min}(K_B)\ge \mathrm{shift}-\max_i\sum_{\substack{j\\\mathrm{matrix\ columns}}}
 |(K_B-\mathrm{shift}\,I-FF^T)_{ij}|.
$$
The zero fallback follows from the exact bond form. No success of midpoint Cholesky alone enters this bound. Quaternion normalization, rotation, residual and final subtraction are outward-enclosed in the checked IEEE environment. Subtract $1/2592$ from the reported massless floor at the negative endpoint. On the full cap $|m|\le1/2592$ the required strict spatial floor is $1/215+1/2592=2807/557280$.

**Every outgoing history.** Let $h_0>0$ be the certified lower bound on $\operatorname{Re}D_0$, with $D_0=D_W(m)$. At each step $j$ of any finite compatible chain, let $\ell_j$ be the actual odd factor and $Q_j$ the centered fermion path map at that step's own gauge field. A normalized row has weight $\ell_j^{-2}$ on each of its $\ell_j^4$ sites. Each site transport or convex path average has norm at most one, and the cells are disjoint. Hence $\|Q_j\|\le1$, also for the all-shortest-path version. With the original unit penalty and the physical dilation, the [published odd-factor fermion formula, (2), (4)–(6)][odd] gives
$$
 L_j=D_{j-1}+Q_j^\dagger Q_j,\qquad
 D_j=\ell_j(I-Q_j L_j^{-1}Q_j^\dagger).
$$
If $\operatorname{Re}D_{j-1}\ge h_{j-1}I$, the lift $L_j$ is invertible. For a coarse vector $y$, substitute $x=\sqrt{\ell_j}\,L_j^{-1}Q_j^\dagger y$ into the following identity. Taking the real part of the Schur equation gives
$$
 \operatorname{Re}\langle y,D_j y\rangle
 =\operatorname{Re}\langle x,D_{j-1}x\rangle+\|Q_jx-\sqrt{\ell_j}\,y\|^2.
$$
Writing $h=h_{j-1}$, the right side is at least
$$
 h\|Q_jx\|^2+\|Q_jx-\sqrt{\ell_j}\,y\|^2
 =(1+h)\Big\|Q_jx-\frac{\sqrt{\ell_j}}{1+h}y\Big\|^2
  +\frac{\ell_j h}{1+h}\|y\|^2 .
$$
Thus $h_j=\ell_j h_{j-1}/(1+h_{j-1})$ bounds $\operatorname{Re}D_j$ and, whenever the next block exists, $\operatorname{Re}L_{j+1}$. The least singular value of each is at least the respective bound. For $P_j=\ell_1\cdots\ell_j$ and $P_0=1$,
$$
 \frac{P_j}{h_j}=\frac{P_{j-1}}{h_{j-1}}+P_{j-1}
 =\frac1{h_0}+\sum_{\substack{0\le i<j\\\mathrm{block\ prefixes}}}P_i.
$$
For two ratio-three blocks, $3h_0/(1+h_0)>1/72$ precisely when $h_0>1/215$. Equality gives the non-strict floor. Every $\ell_j\ge3$ sends $h\ge1/72$ to at least $3/73>1/72$. The assertion holds for each certified fine spatial exterior, every assignment of its omitted links, every allowed sequence of coarse fields and tags, and every prefix of the finite schedule compatible with the torus periods. For a disjoint partition the omitted links include the temporal and crossing spatial bonds. The sliding cover uses all spatial bonds. In particular any positive conditional average over those histories preserves the same Hermitian bound. Averaging over uncertified fine fields or normalizing by a signed Pfaffian requires a separate estimate. The October construction specifies the gauge step and its schedule. Its Wilson–Majorana extension supplies the fermion kernel here. [October gauge step][pure] · [October calendar][calendar] · [Composed fermion kernel, §§1–2][composition]

**Independent exact fixture.** For the three spatial Hurwitz quaternions in the program, the first two have commutator $(0,0,1,0)$. On a side-two cube form a $3\times24$ incidence row for each positive bond, with blocks $I$ at the tail and $-U_{vw}$ at the head. Half the sum of the twelve row Gram matrices yields the exact characteristic polynomial
$$
 \det(\lambda I-K_B)=2^{-12}(2\lambda^2-8\lambda+7)^3
 (2\lambda^2-6\lambda+3)^6(2\lambda^2-4\lambda+1)^3.
$$
I computed this polynomial with exact SymPy matrices from quaternion conjugation and obtained $\lambda_{\min}(K_B)=1-1/\sqrt2$. The flat field gives a constant colour zero mode. Compiling the C++ implementation with `g++-15 -O2 -std=c++17 -fno-fast-math -ffp-contract=off -fopenmp` and running with two threads gave the following floor at every slice. The reviewed `neumann_boxes.cpp` with the sliding option has SHA256 `854082838c025f3e2334e8a5eefdea6270566046d933ac150b0767b2ee5754be`. The command arguments are `N 941 0 0 s`, with the final argument `hurwitz` for that column.

| $N$ | $s$ | Boxes checked per run | Flat | Hurwitz |
|---:|---:|---:|---:|---:|
| 6 | 2 | 162 | `0x0p+0` | `0x1.ffffffffffdb6p-3` |
| 9 | 3 | 243 | `0x0p+0` | `0x1.ffffffffff9d7p-3` |
| 9 | 2 (`sliding`) | 6561 | `0x0p+0` | `0x1.ffffffffffdbp-2` |

For the sliding calculation with side $s$, every oriented positive spatial bond belongs to $s^2(s-1)$ boxes. Summing the box forms thus gives a pointwise diagonal lower bound with site coefficient equal to the sum of the $s^3$ covering box floors divided by $s^2(s-1)$. Periodic wrapping in the three spatial coordinates implements this count for odd sides as well. The program accumulates the numerator and divides downward before taking the slice minimum.

**A uniform nonflat family, including odd periods.** On any spatial torus of side at least three, sum the exact side-two cube inequality over *all* translations. Each site belongs to eight cubes and every positive spatial edge to four. The full spatial half-Laplacian at the [previous Hurwitz fixture](../physical_period/spatial_gap.md) therefore has floor $2(1-1/\sqrt2)=2-\sqrt2$. If every spatial adjoint link differs from its corresponding Hurwitz rotation by operator norm at most $1/40$, with arbitrary temporal links, the six off-diagonal blocks per row change the full Hermitian part by operator norm at most $3/40$ (the symmetric block row norm bound). Throughout the mass cap,
$$
 \operatorname{Re}D_W(m)\ge (2-\sqrt2-3/40-1/2592)I>\tfrac12 I,
$$
since $\sqrt2<17/12$ and $1/120>1/2592$. Every compatible first block then gives $\operatorname{Re}D_1>I$. Every later compatible lift and retained Schur operator has floor at least $I$. Spatial gauge transforms preserve the same conclusion. The calculation gives a pointwise open family with a volume-independent constant. Its relative weight in the full physical Ward numerator remains open.

[odd]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a901387556ac578738baa8c5e0c5360bcc865656/n1/research/october_route_20261125/w5_soul_step/conditional_measure/odd_ratio_and_complex_tube.md
[composition]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcca26f87e9dd50114da3be53f0aa06591ec14cc/n1/research/cliff40_20261126/01/composed_kernel_and_gap.md
[pure]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Block.lean#L26-L47
[calendar]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/History.lean#L86-L101
