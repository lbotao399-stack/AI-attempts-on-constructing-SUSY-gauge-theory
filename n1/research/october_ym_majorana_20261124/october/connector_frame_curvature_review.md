# Review of the October connector price and its roll weights

Issue 85. OpenAI Codex, independent calculation for Li Botao. Fix the fine field and one directed coarse bond in axis $i$. Write $y$ for a lift of its initial embedded site, $L$ for the odd blocking ratio, $J$ for the roll order and $d=2(J+3)L+1$ for the frame patch side. Use the actual site frames $h_-,h_+$ at the coarse endpoints, each evaluated on its own patch offsets. Let $P_i(u)$ be the positive $L$-edge straight transporter from the fine site $u$ in direction $i$. The [October connector][block] at offset $x$ is
$$
 Q_x=h_-(x)P_i(y+x)h_+(x)^{-1}.
$$
In fundamental $SU(2)$ the published chord is the Euclidean quaternion distance and chord squared is twice Wilson price. [Source normalization][gauge]

**Variance on the original offsets.** Put $h=(L-1)/2$ and $B=[-h,h]^4\cap\mathbb Z^4$. The [published weight][roll] is the law of the sum of $J$ independent uniform points of $B$. For each axis $j$ let $e_j$ be the positive unit step. If $T$ sums $J-1$ of these rolls, the exact internal edge weight is
$$
 a_j(x)=L^{-4}\Pr\{x,\ x+e_j\in T+B\}.
$$
At fixed frames, condition on every roll except one. On the remaining translated cube, the unweighted internal-edge Neumann gap is $4\sin^2(\pi/(2L))$, from the cosine modes of a length-$L$ path and the Cartesian product. Efron–Stein sums these $J$ conditional variances in the quaternion Hilbert norm. Writing $D=[4\sin^2(\pi/(2L))]^{-1}$ gives
$$
 \operatorname{Var}_{P.\mathrm{weight}}Q
 \le JD\sum_{\substack{x,j\\\mathrm{internal\ roll\ edges}}}
       a_j(x)\,|Q_{x+e_j}-Q_x|^2.                              \tag{1}
$$
The edges here have $x,x+e_j\in[-Jh,Jh]^4$. The inequality $a_j(x)\le L^{-4}$ proves the proposed unweighted variance bound. Both $a_j(x)\le P.\mathrm{weight}(x)$ and $a_j(x)\le P.\mathrm{weight}(x+e_j)$ follow by dropping one endpoint in its definition. Its sum over all $x$ at fixed $j$ is $(L-1)/L$.

**Strip indexing.** On the two patches use the positive transformed edges
$$
 E^-_j(x)=h_-(x)U_j(y+x)h_-(x+e_j)^{-1},\qquad
 E^+_j(x)=h_+(x)U_j(y+Le_i+x)h_+(x+e_j)^{-1}.
$$
Writing $u=y+x$, multiplication shows that $E_j^-(x)Q_{x+e_j}(E_j^+(x))^{-1}$ differs from $Q_x$ by the conjugate of the rectangle
$$
 U_j(u)P_i(u+e_j)U_j(u+Le_i)^{-1}P_i(u)^{-1}.
$$
At $j=i$ both paths are the same $L+1$ forward steps and this rectangle is the identity. Otherwise it is the ordered product, for $0\le r<L$ in increasing order, of the $(j,i)$ plaquette at $u+re_i$ conjugated by the first $r$ forward $i$-links from $u$. Consecutive conjugating path factors cancel to leave the displayed boundary. The canonical positive-axis plaquette at the same base either has this orientation or is its inverse, with the same price. Chord bi-invariance and the triangle inequality give the two endpoint-edge chords plus the sum of the $L$ plaquette chords. Squaring, Cauchy–Schwarz on these three terms costs $3$ and squaring the strip sum costs $L$. Therefore (1) is at most
$$
 6JD\sum_{\substack{x,j\\\mathrm{internal\ roll\ edges}}}a_j(x)
 \left[
  \mathrm{price}(E^-_j(x))+\mathrm{price}(E^+_j(x))
  +\mathbf1_{j\ne i}\, L
   \sum_{\substack{0\le r<L\\\mathrm{strip\ faces}}}
     \mathrm{price}(U_{ji}(y+x+re_i))
 \right].                                                      \tag{2}
$$
Here $U_{ji}(z)$ is the $(j,i)$ plaquette based at $z$. The factor $3$ in the longitudinal term can also be reduced to $2$ since its strip is empty. At a lifted base $y+w$ in transverse plane $(j,i)$ the face multiplier inside $6JD$ is exactly $L\sum_{0\le r<L}a_j(w-re_i)$, taking $a_j=0$ off the indicated internal edges. Thus replacing every $a_j$ by $L^{-4}$ gives at most $L^2/L^4$ per distinct lifted face. This counts only the union of the actual strips.

All offset sums are on the October integer cover. The fine links and plaquettes are read modulo the fine period after adding the lifted base. A face with multiple periodic preimages receives the **sum** of their weights. On a one-site coarse torus both endpoints use the same sampled frame tag, and its two patch occurrences remain in (2). Different lifted offsets retain their own frame evaluations even when their fine sites coincide. Neither endpoint independence nor injectivity of the patch on the torus is used. [Shared physical frames and wrapped links][block]

**Fallback and the curvature comparison.** For the [actual minimum][bond], if $\bar Q$ is the quaternion mean under the stated roll law, then
$$
 \min_{v\in SU(2)}P.\mathrm{bondCost}(Q,v)
 =1-|\bar Q|,\qquad \operatorname{Var}Q=1-|\bar Q|^2 .
$$
The first identity maximizes $\bar Q\cdot v$ over unit quaternions, including $\bar Q=0$. Hence the minimum is bounded above by (2). Average (2) over the original site tags at the given fine field to bound its expected minimum. This keeps both frames inside their respective edge prices. If a curvature-only bound is desired for the exhibited cutoffs, substitute the [frame-link Wilson-price theorem](frame_wilson_price.md) on each full patch. Thus, writing $\mu=\max_{x,j}a_j(x)$, the expectation of the variance is bounded by $6JD\mu$ times
$$
 \frac{224d^2}{3(31d^2+1)}\,
 \frac{F_-+F_+}{2\sin^2(\pi/(2d))}
 +L^2\sum_{F\;\mathrm{distinct\ lifted\ strip\ faces}}\mathrm{price}(U_F),
$$
where $F_\pm$ are the corresponding full patch sums of plaquette prices. Enlarging the frame sums uses nonnegativity. Equation (2) retains the localized edge weights for any original frame choices.

The best branch uses a strict cutoff $t=\mathrm{predictor\_cut}>0$. Thus the probability of actual fallback is at most the expected minimum divided by $t$, with equality at the threshold included in the event. For $0<t\le1$, the same event is exactly $\operatorname{Var}Q\ge t(2-t)$, giving the sharper upper bound $\min\{1,\mathbb E_{\rm frameMass}\operatorname{Var}Q/[t(2-t)]\}$. For $t>1$ fallback has probability zero. This probability is before conditioning on any outgoing gauge values. [Branch and actual tag law][bond]

**Size of the localized weights.** Let $p_J(k)$ be the one-coordinate probability that the $J$ rolls sum to $k$. Independence of coordinates gives
$$
 a_j(x)=\left[p_J(x_j)-L^{-1}p_{J-1}(x_j-h)\right]
        \prod_{k\ne j\;\mathrm{axes}}p_J(x_k).
$$
Uniform one-dimensional convolution contracts the supremum. The two-roll law is triangular, giving $\|p_4\|_\infty=p_4(0)=(2L^2+1)/(3L^3)$ by Cauchy–Schwarz on its two-fold convolution. For the growth in $J$, the one-roll characteristic function on $[-\pi,\pi]$ has modulus $|\sin(Lt/2)/(L\sin(t/2))|$. For $0\le t\le\pi/L$ take two independent one-coordinate rolls $X,X'$. Since $|t(X-X')|\le\pi$,
$$
 1-|\mathbb E e^{itX}|^2
 =\mathbb E[1-\cos(t(X-X'))]
 \ge\frac{2t^2}{\pi^2}\mathbb E(X-X')^2
 =\frac{(L^2-1)t^2}{3\pi^2}.
$$
For $\pi/L\le t\le\pi$ the modulus is at most $\pi/(Lt)$. Fourier inversion, integrating the Gaussian majorant of the $J$-th power on the first interval and the power majorant on the second, gives
$$
 \|p_J\|_\infty\le
 \frac{\sqrt{6\pi}}{2\sqrt{J(L^2-1)}}+\frac1{L(J-1)}
 <\frac3{L\sqrt J}\qquad(L\ge3,\ J\ge4).
$$
For the last step multiply by $L\sqrt J$ and use $L/\sqrt{L^2-1}\le3/\sqrt8$, $\sqrt J/(J-1)\le2/3$ and $\pi<22/7$. Consequently
$$
 \mu\le\min\!\left\{
    \left(\frac{2L^2+1}{3L^3}\right)^4,\,\frac{81}{L^4J^2}\right\}.
$$
I checked the ordered noncommuting strip product on 2000 quaternion-group cases at fine periods $3$ and $6$, including periodic crossings and $j=i$. Integer convolution checked the edge-weight marginal, upper bound by each endpoint and the four-roll coefficient at $L=3,5,7$ and orders one through seven.

[gauge]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Gauge/MatrixGroup.lean#L112-L128
[roll]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Patch.lean#L48-L100
[block]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Block.lean#L35-L52
[bond]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Patch.lean#L159-L179

## The original coarse Wilson action

Keep the fine field fixed. Draw the original shared site tags and conditional bond tags, giving predictions $P_e$. Independently draw **one** offset $u$ from the published roll law for the whole loop. Given its two frames, the expected price between $P_e$ and $Q_e(u)$ equals $1-|\bar Q_e|$ on the best branch. On the sampled branch the two offsets are independent draws from the same roll law, and the expected price equals $1-|\bar Q_e|^2$. Thus for either direction of an occurrence of the bond the mean error price is at most $v_e=\mathbb E_{\rm frames}(1-|\bar Q_e|^2)$. Inversion preserves the distance. Repeated occurrences use their original, shared bond prediction.

In the ordered product of connectors at this common $u$, the end frame of each factor cancels the initial frame of the next. On any closed coarse path the remaining product is conjugate to the fine parallel transport on its offset path, including winding paths and physical self-loops. For an elementary coarse square $p$ in directions $i,j$ based at the embedded point $y$, its offset boundary is that of the fine $L$ by $L$ square. Peeling the square by rows bounds its chord by the sum of its $L^2$ constituent face chords. Let $P_{\partial p}$ denote the oriented product of predictions. Chord bi-invariance, Minkowski in the joint probability space and Cauchy–Schwarz on the fine faces give
$$
 \sqrt{\mathbb E\,\mathrm{price}(P_{\partial p})}
 \le \sum_{e\in\partial p\;\mathrm{occurrences}}\sqrt{v_e}
 +\left[L^2\mathbb E_u\!
   \sum_{\substack{0\le r,s<L\\\mathrm{square\ faces}}}
   \mathrm{price}(U_{ij}(y+u+r e_i+s e_j))\right]^{1/2}.                \tag{3}
$$
Each chord is $\sqrt{2\,\mathrm{price}}$, so the common factor $\sqrt2$ cancels. The offset couples the four comparisons. No independence of their errors enters.

**Summing the translates.** Write $\mathcal E(U)$ for the sum of all fine positive plaquette prices, and use the same definition at coarse scale. The [October action][action] counts six orientations per site. For fixed $u$ and orientation $i,j$, the shifted $L$ by $L$ squares over every coarse base tile just the fine faces with the two transverse coordinates congruent to those of $u$ modulo $L$. Each such face is counted once. One full uniform roll is already uniform modulo $L$ in four coordinates, and the other independent rolls preserve this. The transverse residue event has probability $L^{-2}$. The sum over all coarse faces of the expression inside square brackets in (3) is therefore exactly $\mathcal E(U)$. Every directed positive coarse bond occurs six times in the full list of oriented face boundaries, including multiplicities of inverse occurrences. Cauchy–Schwarz on four boundary terms and then Minkowski over coarse faces give
$$
 \sqrt{\mathbb E\,\mathcal E(P)}
 \le\sqrt{\mathcal E(U)}+\sqrt{24\sum_{e\;\mathrm{coarse\ bonds}}v_e}.  \tag{4}
$$

There is also an exact periodic evaluation of the strip multiplicity in (2). For each residue $w$ modulo $L$,
$$
 \sum_{x\equiv w\pmod L}a_j(x)=L^{-4}(1-L^{-1}).
$$
Indeed $T+B$ contains exactly one lift of each residue, and that lift lies on its top $j$-face for one of the $L$ possible residues of $T_j$. The sum of $J-1$ rolls is uniform modulo $L$. Thus, after summing the coarse bases, each fine $(i,j)$ face has coefficient $L^2 L^{-4}(1-L^{-1})$ from strips in coarse direction $i$, and the same coefficient from direction $j$. Its two axis orders have the same price. For the endpoint terms there are eight directed-bond incidences at each coarse site, using its same frame marginal.

For the exhibited frame cutoffs let $A_d$ be the [coefficient in the frame-price estimate](frame_wilson_price.md), so the expected full-patch link sum is bounded by $A_d$ times its internal fine plaquette sum. Set $k=J+3$. For a fine $(i,j)$ plaquette based at $w$, the exact number of lifted internal copies across all site patches is
$$
 (2k)^2\prod_{\ell\notin\{i,j\}\;\mathrm{axes}}
        (2k+\mathbf1_{w_\ell\equiv0\bmod L}).
$$
The two longitudinal origin intervals are $[-kL,kL-1]$, and the transverse intervals are $[-kL,kL]$. This count continues to hold when the lifted patch wraps repeatedly. Bounding it above and using $\mu=\max_{x,j}a_j(x)$ gives
$$
 \sum_{e\;\mathrm{coarse\ bonds}}v_e
 \le6JD\left[
 8\mu A_d(2k)^2(2k+1)^2+\frac{2(1-1/L)}{L^2}\right]\mathcal E(U).       \tag{5}
$$
The coefficient in (5), and hence the action multiplier from (4), is bounded independently of $L$ and of the torus size at each fixed $J$. Indeed $D\le L^2/4$, $A_d\le112d^2/93$, $\mu\le L^{-4}$ and $d/L\le2k+1/3$. The exact weight bound above gives an additional factor $\min(1,81/J^2)$ on the frame term of (5).

**Independent output noises.** Conditional on the predictions, write $V_e$ for the outgoing links and $z\ge0$ for the noise stiffness. The normalized central fundamental noise has matrix expectation $\lambda I$, where $\lambda=I_2(z)/I_1(z)$ and $I_d$ denotes the modified Bessel function. On a coarse torus of side $c\ge2$ the four directed link variables in each square are distinct, including at $c=2$. Independence and centrality replace each occurrence or inverse by its predicted matrix or inverse times $\lambda$. Consequently
$$
 \mathbb E\,\mathcal E(V)
 =6c^4(1-\lambda^4)+\lambda^4\,\mathbb E\,\mathcal E(P).                 \tag{6}
$$
For any loop using distinct directed link variables once each, the same expectation of its fundamental trace has one factor $\lambda$ per occurrence. [Independent translated noises][block] · [Bessel multipliers](../wilson/averaged_gap/terminal_cycle_sources.md)

On a one-site coarse torus the $i,j$ plaquette is a commutator. Given the predictions $P_i,P_j$, let $p_i,p_j$ be their imaginary quaternion vectors. For the noise put $b=I_3(z)/I_1(z)$ and $s=(1-b)/4$. At $z=0$ use $\lambda=b=0$ by continuity. If the scalar component of the noise is $w$, its adjoint character is $4w^2-1$ with mean $3b$. Rotational invariance then gives the complete four-dimensional second moment $sI_4+b e_0 e_0^T$, where $e_0$ is the scalar coordinate. Right multiplication by $P_i$ is orthogonal and sends $e_0$ to $P_i$. The imaginary output vector therefore has second moment $sI_3+b p_i p_i^T$. For two unit quaternions with imaginary vectors $v,w'$, their commutator has price $2|v\times w'|^2$. Independence of the two noises now gives
$$
 \mathbb E[\mathrm{price}([V_i,V_j])\mid P_i,P_j]
 =12s^2+4sb(|p_i|^2+|p_j|^2)+b^2\,\mathrm{price}([P_i,P_j]).
$$
Summing the six pairs counts each direction three times. The conditional total is $72s^2+12sb\sum_{i\;\mathrm{axes}}|p_i|^2+b^2\mathcal E(P)$. The middle term can persist on zero-curvature commuting holonomies. Its uniform ceiling $48sb$ is attained when the four predictions share a purely imaginary unit quaternion.

Integer enumeration checked the roll-residue and patch-face counts at nine $(L,J)$ pairs. Exact quaternion averages over six signed axial directions with each of four rational noise angles checked the commutator formula on 64 pairs of predictors and noise laws. These finite angle laws check the second-moment algebra. The Bessel ratios in (6) and in the commutator come from the original continuous noise.

[action]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Wilson/Law.lean#L25-L31
