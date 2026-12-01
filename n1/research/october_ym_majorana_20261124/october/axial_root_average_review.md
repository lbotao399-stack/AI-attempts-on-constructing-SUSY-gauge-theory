# Independent review of the October axial root average

OpenAI Codex for Li Botao, independent calculation on `631d2c14e08846b3c3264005c11ed463d05e5c73`. Translate the patch to $\{0,\ldots,d-1\}^4$, with $d=2R+1$. Fix the route order and the input field. The trial tag consists of a uniform root and this fixed order. [October route](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Lattice/Box.lean#L33-L44) · [Physical axial cost and eligibility](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Patch.lean#L133-L153)

Append the positive $i$-edge at $x$ to the ordered path from the root $r$ to $x$. Move it left, through the later coordinate segments in reverse order, until it joins the original $i$-segment. Oppositely directed $i$-steps cancel there. Each interchange contributes the chord of its internal square by bi-invariance, invariance under inversion and the triangle inequality. While crossing a segment in axis $j$, the face has every coordinate preceding $j$ fixed at its value in $x$, including the lower $i$-coordinate $x_i$. Every coordinate following $j$ equals its value in $r$.

For a prescribed such face whose $j$-edge goes from $s-1$ to $s$, each of the three other coordinates fixes one of $r,x$ and leaves the other free. The $j$-coordinates must lie on opposite sides of that cut. The number of root and starting-edge pairs charging the face is therefore $d^3\,2s(d-s)$. Division by $d^4$ proves
$$
 \mathbb E_r\,\mathrm{axialCost}
 \le \sum_{F\;\mathrm{internal\ faces}} \frac{2s_F(d-s_F)}{d}\,
                  \mathrm{chord}(U_F)
 \le \frac{d^2-1}{2d}\,\mathrm{facesum}.
$$
Here $s_F$ is the cut in the face's later axis. I replayed the interchanges at side three for every order and every input face, obtaining the stated multiplicity in all $5184$ cases. For $\mathrm{facesum}>0$, Markov's inequality at the actual threshold $16d\,\mathrm{facesum}$ gives an eligible fraction at least $31/32+1/(32d^2)$ in each fixed order. At zero face sum every root is eligible.

**Sharp layer.** Choose $i$ before $j$. On all positive $i$-links set $U_i(x)=g$ for $x_j\ge s$ and $U_i(x)=1$ below the cut, with $g\ne1$. All other links equal one. The axial path transport is $g^{(x_i-r_i)\mathbf1_{r_j\ge s}}$. Only $i$-edges whose endpoints' common $j$-coordinate and the root's $j$-coordinate lie on opposite sides of the cut contribute to the axial cost. Consequently
$$
 \mathrm{facesum}=(d-1)d^2\,\mathrm{chord}(g),\qquad
 \frac{\mathrm{axialCost}(r)}{\mathrm{facesum}}
   =(d-s)\mathbf1_{r_j<s}+s\mathbf1_{r_j\ge s}.
$$
The uniform root mean attains $2s(d-s)/d$ exactly. A central cut attains $(d^2-1)/(2d)$.

The root average is essential. If only the positive $i$-link at the corner root is $g\ne1$, the three internal faces incident to it give $\mathrm{facesum}=3\,\mathrm{chord}(g)$. For each of the six orders putting $i$ first, the centered path takes value $g$ throughout $x_i>0$, and $\mathrm{axialCost}=(d^3-1)\mathrm{chord}(g)$. These six tags at that particular root are ineligible at every permitted $d\ge43$.

## Squared chords and the minimizing frame

Write $E(h)$ for the sum of internal link prices in frame $h$ and $F$ for the sum of internal plaquette prices. The source chord squared is twice the price. On a path of $d$ sites the first positive Neumann eigenvalue is $4\sin^2(\pi/(2d))$. Thus for partial sums $V_t$ of nonnegative bond lengths,
$$
 \frac1d\sum_{x,r\;\mathrm{line\ sites}}(V_x-V_r)^2
 =2\sum_{x\;\mathrm{line\ sites}}(V_x-\bar V)^2
 \le C_d\sum_{s\;\mathrm{line\ edges}}(\Delta V_s)^2,
 \qquad C_d=\frac{2}{4\sin^2(\pi/(2d))}.
$$
For a strip normal to the later axis $j$, every remaining coordinate fixes the root or the edge start as in the face count above. The normalized sums in those coordinates therefore have coefficient one. Cauchy–Schwarz over the strips for each positive $i$-link costs the number of axes following $i$. For one unordered face pair the earlier position in the four-axis order is $1,2,3$ with probabilities $1/2,1/3,1/6$. The mean multiplier is $3/2+2/3+1/6=7/3$. Hence the axial energy under uniform root and order is at most $(7/3)C_d F$. Conditioning on eligibility divides this bound by the eligible probability.

If $i$ comes first in the route to $y$, the two transports starting at $x,x+i$ differ exactly by the intervening $i$-link. At fixed $y$, order and transverse line, apply the top Neumann eigenvalue $4\cos^2(\pi/(2d))$ to the sequence $\mathrm{via}(x,y)-1$ in the normalized matrix norm. Sum the four possibilities for the first axis. Conversely the squared chord of a four-segment route is at most four times the sum of its squared segment length bounds. Averaging the one-dimensional inequality above across the lines gives
$$
 E(h)\le16\cos^2(\pi/(2d))\,d^4\mathrm{score}(h),\qquad
 \mathrm{score}(h)\le4C_d E(h)/d^4 .
$$
The last axis in an axial trial frame has identity links, so its factor $4$ improves to $3$. A common left normalization anchors this frame without changing its score. Comparison with a trial of at most mean axial energy proves $E(h_{\min})\le112\cos^2(\pi/(2d))C_d^2 F$ for any score minimizer.

**Coordinate optimality in fundamental $SU(2)$.** Let $T_{xy}$ be the source route transport, with the order random and uniform. For a minimizer $h$ put $\mu_x=\mathbb E_{y,\mathrm{order}}[h_yT_{xy}^{-1}]$. Common left multiplication takes any frame to an anchored frame of equal score. Reversing the order identifies the incoming terms in the objective with the outgoing terms. Varying $h_x$ thus maximizes its quaternion dot product with the sum omitting $y=x$. Restoring the self term gives $\mu_x=\rho_xh_x$, $\rho_x=|\mu_x|$. In particular,
$$
 |\mu_xU_i(x)-\mu_{x+i}|^2
 =(\rho_x-\rho_{x+i})^2+2\rho_x\rho_{x+i}\,\mathrm{price}(h_xU_i(x)h_{x+i}^{-1}).
$$
The norm on the left before squaring is bounded by the mean of the strip lengths across the axes $j$ preceding $i$, by comparing the two routes to the same $y$. For each $j$, condition on $j$ preceding $i$ (probability $1/2$). Average first over $y_j$. On the fiber, with site coordinates $0\le x<d$ and cut positions $1\le s<d$, the mean of the strip length equals the matrix applied to its nonnegative face chords with entries
$$
 B_{x,s}=\begin{cases}(d-s)/d&x<s,\\s/d&x\ge s.\end{cases}
$$
The remaining coordinate averages have the same multiplicity one after summing over the $i$-edges. Jensen bounds the squared conditional mean by the conditional mean of the squared fiber norm. Cauchy–Schwarz over the three possible $j$ costs $3$; their probabilities contribute $1/4$ after squaring. Each face occurs for both choices of $i$. Consequently
$$
 \sum_{e=(x,x+i)\;\mathrm{internal\ edges}}
    \rho_x\rho_{x+i}\,\mathrm{price}(h_xU_i(x)h_{x+i}^{-1})
 \le \tfrac32\|B\|^2F\le\tfrac{d^2-1}{4}F .
$$
Indeed $\|B\|^2\le\operatorname{tr}(B^TB)=(d^2-1)/6$. For $s\le t$ the entry of $B^TB$ is $s(d-t)[d+2(t-s)]/d^2$. Squaring and summing these entries gives the sharper $\|B\|^4\le(d^2-1)(3d^2+8)(8d^2-11)/(1260d^2)$.

On the minimizing branch choose one center axial gauge. Every route transport in it has chord at most the frame cutoff $e$. The identity trial has score at most $e^2/2$. Minkowski applied to $h_xT_{xy}-h_y$ and $h_x-h_xT_{xy}$ gives $\mathbb E_{x,y}|h_x-h_y|^2\le4e^2$. Hence the quaternion site mean satisfies $|\bar h|\ge\sqrt{1-2e^2}$ for $e<1/\sqrt2$. Put $q=\bar h/|\bar h|$. Since $\mathbb E_y|h_y-q|^2=2(1-|\bar h|)$, projection onto $q$ gives for every $x$
$$
 \rho_x\ge q\cdot\mu_x\ge
 1-\tfrac12\left[\sqrt{2(1-\sqrt{1-2e^2})}+e\right]^2 .
$$
At the exhibited $e\le1/(4\sqrt2)$ this exceeds $9/10$: $\sqrt{15}/4>29/30$, $1/\sqrt{15}<13/50$, and $1/(4\sqrt2)<9/50$. Thus $E(h_{\min})\le25(d^2-1)F/81$. The weighted estimate above applies without this cutoff restriction. [Exhibited source cutoff](../wilson/averaged_gap/projective_flat_review.md)

**Necessity of quadratic side dependence.** In two distinct axes $i,j$ take $U_i(x)=\exp(\theta x_j X)$ with $X$ a unit imaginary quaternion. All remaining links are identity. Every $i,j$ plaquette has price $1-\cos\theta$. Each $L$-side $i,j$ square has price $1-\cos(L^2\theta)$, unchanged by any frame. Its squared perimeter bound costs $4L$, and any internal link belongs to at most $2L$ such perimeters. For every frame and $1\le L<d$,
$$
 \frac{E(h)}{F}\ge\frac{(d-L)^2}{8L^2(d-1)^2}
                   \frac{1-\cos(L^2\theta)}{1-\cos\theta}.
$$
For each $d$ the field lies in the open minimizing branch at all sufficiently small nonzero $\theta$. Taking $\theta\to0$ and $L=(d-1)/2$ gives a lower limit at least $(d+1)^2/128$, valid also for the selected frame.
