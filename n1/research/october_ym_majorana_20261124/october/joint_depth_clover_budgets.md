# Simultaneous clover sources at every occupied October depth

Issue 149, Wilson–Majorana B08/C14. Li Botao and OpenAI Codex. Use the original negative running mass $m=-12/(25\beta)$, $g^2=4/\beta=K_0/\log N$, and any admissible finite number $p$ of sampled October steps, including depths growing with $N$. Mark any of the six physical clover color vectors $B_{j,c}$ at each level $0\le j\le p$. Each is half the sum of its four oriented imaginary quaternion leaves at its own site. Couple all levels through the same original $g$ in the exponential $\exp(\sum_{j,c}J_{j,c}\cdot B_{j,c}/g)$. Here $J_{j,c}$ is a complex color source with the bilinear pairing. Write $Z(J)$ for the full signed expectation divided by the original signed vacuum.

**The exact mask coefficients.** For step $j$ use its ratio $L$, roll order $J$ and $d=2(J+3)L+1$ in the [fieldwise outgoing-face inequality (1)](outgoing_plaquette_masks.md). In this paragraph $J$ denotes the integer roll order. Write $H$ for its connector coefficient. Multiplying (1) by nonnegative face coefficients $s$ and summing defines two nonnegative arrays. Write $A_j s$ for the collected fine-face coefficients, including both endpoint patches, and $U_j s$ for the noise coefficients, namely nine times the sum of $s_P$ over incident boundary-edge occurrences. The exact bounds are
$$
 \begin{aligned}
 \|A_js\|_\infty&\le D_j\|s\|_\infty,&
 D_j&=9L^2+1728H(2J+6)^2(2J+7)^2,\\
 \|A_js\|_1&=R_j\|s\|_1,&
 R_j&=9L^4+288H\,6d^2(d-1)^2,\\
 \|U_js\|_\infty&\le54\|s\|_\infty,&
 \|U_js\|_1&=36\|s\|_1 .
 \end{aligned}
$$
All norms here take the maximum or the sum of the nonnegative coefficients after repeated lifted occurrences have been collected on their physical faces and bonds. Write $v_j=\max(1,z_j)$ for the noise scale at actual stiffness $z_j\ge0$. With $b_0=\beta$ choose positive bounds for the insertion coefficients recursively by
$$
 b_j=\min\left\{\frac{b_{j-1}}{2D_j},\ \frac{v_j}{54},\
                \left(\frac{R_j}{b_{j-1}}+\frac{36}{v_j}\right)^{-1}\right\}.
                                                                    \tag{1}
$$
For $0\le u\le v_j/2$, the exact noise integral ratio satisfies $\log c_{z_j}(u)\le3(\log2)u/v_j$. For $z_j\ge1$ this follows from the Bessel bound. For $0\le z_j<1$ the Haar probability and $0\le Y\le2$ give $\log c_{z_j}(u)\le2u\le3(\log2)u$. This includes a Haar noise step at $z_j=0$.

Let $a_j$ be any deterministic array of inserted face coefficients $0\le a_{j,P}\le b_j/4$ at each level. Set $s_p=a_p$ and $s_{j-1}=a_{j-1}+A_js_j$. By backwards induction $\|s_j\|_\infty\le b_j/2$ and $\|U_js_j\|_\infty\le v_j/2$. The last entry of (1) gives $\|A_js_j\|_1/b_{j-1}+\|U_js_j\|_1/v_j\le\|s_j\|_1/b_j$. Summing over steps cancels all intermediate arrays:
$$
 \frac{\|s_0\|_1}{\beta}
  +\sum_{\substack{1\le j\le p\\\mathrm{steps}}}\frac{\|U_js_j\|_1}{v_j}
 \le \sum_{\substack{0\le j\le p\\\mathrm{levels}}}\frac{\|a_j\|_1}{b_j}.
$$
Integrate the genuine independent last-step increments conditionally, then repeat backwards. The fine all-orientation comparison at $s_0\le\beta/2$ is used once. For the absolute vacuum law the log moment of all inserted prices is thus at most $3(\log2)\sum_{j=0}^p\|a_j\|_1/b_j+\log(1+Ce^{-c\beta^2})$, where the sum is over the marked levels, with common onset and prefactor independent of $p$. No independence of consecutive fields is used.

**Sources with a common fine site.** At a fine site $x$ let $J_{j,x}$ collect the six color sources at the level-$j$ site embedded at $x$, or zero if there is no such site. Its norm is the Euclidean product norm over the six color vectors. Define $S_x=\sum_{0\le j\le p\;\mathrm{levels}}\sqrt{\beta/b_j}\,\|\operatorname{Re}J_{j,x}\|$, and, when $S_x>0$, let $w_{j,x}=\sqrt{\beta/b_j}\,\|\operatorname{Re}J_{j,x}\|/S_x$. Set the weights to zero when $S_x=0$. The original [kernel covariance][covary] rotates all clovers embedded at $x$ by the **same** adjoint rotation and allows independent Haar rotations at distinct fine sites. This applies to the full joint density after transforming the fine and intermediate links.

Let $T_{j,x}$ sum the 24 level-$j$ face prices at that clover site, counting corners. The four-leaf inequality gives $\sum_{c\;\mathrm{planes}}|B_{j,c}|^2\le2T_{j,x}$. The sum of the absolute sizes of all real source couplings at $x$ is bounded by
$$
 \frac1g\sum_{j,c\;\mathrm{levels,planes}}
       |\operatorname{Re}J_{j,c}|\,|B_{j,c}|
 \le S_x\sqrt{\tfrac12\sum_{j\;\mathrm{levels}}w_{j,x}b_jT_{j,x}} .
$$
The [single-site Haar argument](divided_clover_sources.md) bounds the rotated exponential by $e^{A^2/6}$ when the left side is $A$, since each scalar projection is uniform on $[-1,1]$ and Jensen allows their common rotation. For $S_x^2\le3/4$ use this square bound. For $S_x^2>3/4$ use the unaveraged exponential and $S_x\sqrt{t/2}\le2S_x^2+t/16$ at $t=\sum_j w_{j,x}b_jT_{j,x}$. The resulting **deterministic** level-$j$ face coefficients are
$$
 \frac{a_{j,P}}{b_j}=\frac1{12}\sum_{x\;\mathrm{embedded\ corners\ of}\ P}
          w_{j,x}\min(S_x^2,3/4)\le\frac14,\qquad
 \sum_{j\;\mathrm{levels}}\frac{\|a_j\|_1}{b_j}
   =2\sum_{x\;\mathrm{fine\ sites}}\min(S_x^2,3/4).
$$
The equality counts 24 incident corners at each marked level/site and uses $\sum_jw_{j,x}=1$ whenever $S_x>0$. The signed-to-absolute normalization gives one further factor $Z_{\rm abs}/Z_m=1+O(e^{-c\beta^2})$. Consequently
$$
 |Z(J)|\le(1+Ce^{-c\beta^2})\exp\left[(2+6\log2)
                  \sum_{x\;\mathrm{fine\ sites}}S_x^2\right].             \tag{2}
$$
For the positive Hilbert–Schmidt norm of the undivided fine site-to-site two-row cofactor, the two charge-normalized external spin-color spaces transform unitarily. Its norm is gauge invariant, and is bounded by the sum of the moduli of the $12^2$ fixed entries. The [tilted cofactor estimate](inhomogeneous_two_star.md) at $s_0$ gives (2) with prefactor $C\beta(1+c'/\beta)^{-t'}$ for every fixed $0<c'<29/100$ at fine sheet separation $t'$, still in signed-vacuum units. A fixed colored component's modulus is bounded by this invariant norm.

For the vacuum, replace $\operatorname{Re}J$ by $J$ in $S_x$ and denote the square root of the sum of its squares by $\|J\|_*$. With $C_*=2+6\log2$, the ball $\|J\|_*\le 1/(5\sqrt{C_*})$ has $|Z(J)-1|\le e/10$. Indeed $Z(0)=1$, its linear coefficient vanishes by a single-site Haar rotation, and (2) bounds $|Z(tJ)|$ by $2e$ on $|t|=(\sqrt{C_*}\|J\|_*)^{-1}$. Summing Cauchy's bounds from degree two gives the stated radius. The order-$k$ connected directional derivative is bounded by $k![-\log(1-e/10)](5\sqrt{C_*}\|J\|_*)^k$. The cofactor estimate only supplies an upper bound in vacuum units. The physical signed Ward products retain their own normalization and sign tests.

[covary]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Branch/Covariant.lean#L56-L68
