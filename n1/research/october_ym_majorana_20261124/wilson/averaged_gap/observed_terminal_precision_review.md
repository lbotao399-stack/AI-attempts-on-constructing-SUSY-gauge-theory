# Review of the conditional terminal precision and site derivatives

Issue 149, Wilson–Majorana. I checked the [terminal calculation](observed_terminal_precision.md) against the deep part of the [all-depth estimate][forest] and the [composed Majorana kernel][kernel]. Write $L=3^k$ for the product of the block factors, $\beta$ for the fine stiffness and $h'=((1-\theta)u-12/25)/\beta$ for the strict angular margin. Keep the hypotheses of the deep estimate, including its thermal seam, fixed patch, allowed fine-link prescriptions and $-12/(25\beta)\le m\le0$.

**Conditional denominator.** On the clean event $G$ the fine mass bonus vanishes. Dropping the positive crossing gradients gives $\operatorname{Re}D_W(m)\succeq h'I$ there before adding the clamped penalty. Let $P$ be the oriented clamped fine Pfaffian and put the entire positive $\det(c_L)^{1/2}$ into $d\nu$. The unobserved signed body is $Z_{\rm cl}=\int P\,d\nu$. For any prescribed $s$ distinct raw positive output bonds, let $a$ be their density conditional on the history before their transition. With fixed final tags, the common Haar normalizer cancels in the upper/lower ratio $e^{2zs}$, where $z$ is the last noise stiffness. Integrating unobserved raw bonds and then the actual tags preserves both bounds. Every fermion coefficient has already been determined by that incoming history. The density is continuous in the prescribed values by dominated convergence at each finite volume. This defines the conditional calculation at every assignment, even with fine links pinned.

For the positive good mass $J=\int_G aP\,d\nu$ and the raw $2r$-fine-row comass $F_r$, the forest estimate gives
$$
 \frac{\int_{G^c}aF_r\,d\nu}{J}
 \le \frac{(C_r\beta)^r C_r e^{-c_r\beta^2+2zs}}
 {1-C_0e^{-c_0\beta^2}} .
$$
Indeed $J\ge(\inf a)(1-C_0e^{-c_0\beta^2})Z_{\rm cl}$ while the bad numerator costs only $\sup a$. Call the right-hand side at $r=0$ $\epsilon$. The observed signed body lies in $[(1-\epsilon)J,(1+\epsilon)J]$. Thus $zs=o(\beta^2)$ gives strict positivity eventually. Full output on side $N/L$ has $4(N/L)^4$ positive bonds including all directional labels on small tori. At bounded $z/\beta$ it suffices that $(N/L)^4=o(\beta)$. [Last October transition][transition]

**The lower Hermitian bound.** On $G$, put $A=D_W(m)+L^{-1}Q_L^\dagger c_L^{-1}Q_L$ as in the composed kernel. Given a terminal vector $y$, take $x=L^{-1/2}A^{-1}Q_L^\dagger c_L^{-1}y$. The first block of the joint matrix times $(x,y)$ is zero. The second block is $G_L^{-1}y$, where $G_L$ is the history covariance. Consequently
$$
 \operatorname{Re}(y,G_L^{-1}y)
 =\operatorname{Re}(x,D_W(m)x)
    +\|c_L^{-1/2}(y-L^{-1/2}Q_Lx)\|^2 .
$$
The triangle inequality on $y=(y-L^{-1/2}Q_Lx)+L^{-1/2}Q_Lx$, followed by scalar Cauchy–Schwarz, bounds $\|y\|^2$ by the last display times $\|c_L\|+(Lh')^{-1}$. Iterating the site-diagonal contact recursion starts at zero and sums $3^{-1}+\cdots+3^{-k}=(1-L^{-1})/2$ as its norm upper bound. The empty last innovation gives $c_L\succeq I/3$.

On every history the quadratic numerator is the sum of $P c_L^{-1}$ and the signed cofactor term obtained by contracting the first complementary fine tensor against $L^{-1/2}Q_L^\dagger c_L^{-1}$ on both sides with the original charges. Its norm is bounded by $3F_0+9F_1/L$. This is an undivided Berezin identity at zeros of $P$. On $G$, $\|A^{-1}\|\le1/h'$ also gives $\|G_L^{-1}-c_L^{-1}\|\le9/(Lh')$. Applying the bad estimate at $r=0,1$ and dividing by the observed body gives for $L\ge\beta$
$$
 \operatorname{Re}\langle G_L^{-1}\rangle_a
 \succeq\left[\big((1-L^{-1})/2+(Lh')^{-1}\big)^{-1}
          -C e^{-c\beta^2}\right]I .
$$
Fermion parity makes this the charge-stripped logarithmic Hessian at zero. Since all clean covariances have Hermitian part at least $c_L$, the clean precisions have norm at most three. Replacing the conditioned signed mean by the normalized positive clean mean costs $C e^{-c\beta^2}$ here in operator norm. The stated comparison to the clean mean of $c_L^{-1}$ follows by adding $9/(Lh')$.

**Sharp opposite bound for the contact.** In each centered three-cell, the center and its eight axial neighbors have unique shortest paths. Their nine distinct column blocks contribute exactly $9I/81$ to $QQ^\dagger$. The other 72 endpoints contribute positive semidefinite blocks. The contact recursion and the one-step contraction therefore give the sharp fieldwise interval
$$
 \frac9{26}(1-27^{-k})I\preceq c_L\preceq\frac{1-3^{-k}}2I .
$$
In fact a lower bound $tI$ at the preceding stage becomes $(1+t/9)I/3$ at the next. Starting at zero gives the left endpoint. For equality on a fixed color plane, in each individual cell use local integer coordinates. On a positive edge in direction $\mu=1,2,3,4$, choose the fundamental link $I$ if the sum of its initial coordinates in the preceding directions is even, and $\operatorname{diag}(i,-i)$ otherwise. On the plane perpendicular to the common color axis, these links act by $+1$ and $-1$, respectively. The product around every internal elementary square is $-1$ on this plane. For an endpoint with at least two nonzero offsets, interchange the first two steps in each shortest path. This fixed-point-free involution reverses the sign and preserves the thermal seam factor. Its paired average vanishes. The 81 endpoints grouped by the number of nonzero offsets have multiplicities $(1,8,24,32,16)$. Direct integer enumeration of their $(1,8,48,192,384)$ paths gives the plane Gram eigenvalue $1/9$. Each site belongs to one cell, so all internal links can be assigned simultaneously. Repeat at every incoming scale with the same color plane and arbitrary intercell links. The charged contact then follows the scalar lower recurrence with equality at every site. Identity links attain the upper endpoint. These witnesses establish fieldwise sharpness for unrestricted histories.

On the clean set $\operatorname{Re}G_L\succeq c_L$. Hence $\|G_L^{-1}\|\le 26/[9(1-27^{-k})]$. The preceding bad-cofactor integral transfers this operator-norm upper bound to the actual observed Hessian, with an additional $Ce^{-c\beta^2}$ for $L\ge\beta$. In particular when $L/\beta\to\infty$ the lower limiting Hermitian eigenvalue is at least $2$ and the upper limiting operator norm is at most $26/9$.

**Ordered terminal derivatives.** For $2p$ site-supported unit directions, choose the $2r$ acting on the linear term of the kernel. Each selected pullback has norm at most $3/\sqrt L$. The remaining derivatives evaluate the exterior exponential of the skew contact $-C_c c_L^{-1}$, where $C_c$ is the terminal charge. Their contact Pfaffian has modulus at most $3^{p-r}$ by the exterior Gram inequality, even for dependent directions. A nonzero term leaves an even number of contact legs at each site. Thus the selected legs have exactly the original local parities and $2r\ge o$, where $o$ counts odd-occupancy sites. The number of possible selections at fixed $r$ is at most $\binom{2p}{2r}$. The clean normalized fine tensor costs $(h')^{-r}$ and its bad cost is bounded above. For each fixed $p$, summing the ordered terms proves the bound $C_p(\beta/L)^{o/2}$ for $L\ge\beta$. Unselected local contacts survive in the even sector. The exterior coefficient is taken before any normalization in both sectors.

I also checked the parity expansion in exact rational arithmetic on six fine and six terminal coordinates, with three terminal sites of two charge coordinates each, $L=9$, $Q_L$ scalar by site with entries $(1,2/3,1/2)$, and $c_L$ scalar by site with entries $(1/3,7/18,4/9)$. For each of two fine blocks the 32 even terminal subsets gave 183 choices of linear legs. Direct principal Pfaffians agreed with the signed sums and every term with $2r<o$ vanished. In the saturated check the clamped fine skew block was zero. Its first nonzero coefficient had all six terminal legs and absolute value $(1\cdot4/7\cdot3/8)^2=9/196$ before the common contact determinant. This checks the undivided formula even when all lower complementary Pfaffians, including the vacuum, vanish.

The earlier [October precision estimate][precision] integrates the terminal links. The earlier [cycle observation estimate](terminal_cycle_sources.md) controls clamped fine sources on its stated mass window. The [fixed-output Wilson estimate](../signed_window/physical_terminal_window.md) uses its own 81-path kernel and coisometric pin. The present scope combines the angular mass window, the actual observed October links, and the terminal Grassmann derivatives under their own clamped scalar. The signed Ward products after terminal Berezin integration and the position of their critical mass remain open.

[forest]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/3e2782b34a57388ca348703a7824204cfdc04d9d/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/all_depth_clamped_forest.md
[precision]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/funded_terminal_precision.md
[kernel]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcca26f87e9dd50114da3be53f0aa06591ec14cc/n1/research/cliff40_20261126/01/composed_kernel_and_gap.md
[transition]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Block.lean#L45-L74
