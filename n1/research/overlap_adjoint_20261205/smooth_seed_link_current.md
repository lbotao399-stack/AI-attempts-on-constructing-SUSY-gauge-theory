# A uniform microscopic link-current bound at a smooth detected seed

Issue #305, adjoint overlap C14/C18. Li Botao, operator. OpenAI Codex, proof. Input main `58fbd7b0611039cd06e0ace8ca38b06991ee76a2`. Under the smooth seed, gap and detection hypotheses of [the thin terminal line construction](thin_terminal_lines.md), its flat-seed conclusion extends to the original smooth seed. For any of its permitted fixed-rank physical projections or the invertible vacuum case, the absolute log of the ratio of the perturbed physical Pfaffian to the corresponding seed Pfaffian obeys
$$
 C\bigl(N^{-1}+d^{-1/2}+\sqrt{d/b}\bigr)
$$
as an upper bound, uniformly over all prescribed terminal links. The same bound holds for the undivided anomalous coefficient on a detected pure chiral seed with a matching chiral projection. With $d=\lceil\sqrt b\rceil$ the rate is $C b^{-1/4}$. The estimate concerns the positive lifted Pfaffian on an indexed seed; the original fine vacuum vanishes there.

### Comparing the current at one link with its infinite-lattice free value

Use $L=D+tP$ at the seed, freezing $P$ in the link derivative. The vacuum option uses $P=0$ with a smooth rescaled gap. As in the parent proof let $R(s)=(H-is)^{-1}$ for real $s$. Equations (2)–(3) there give
$$
 \|R(s)L^{-1}\|_{2\to\infty}\le C/(1+|s|),\qquad \|D L^{-1}\|\le C .
$$
For any endpoint site $y$ of a marked fine link, choose an input $\delta_y$ supported in one unit spin and colour direction at $y$. The local blocks needed after differentiating the sign and cycling its finite trace are between the two endpoints of that link in $R(s)L^{-1}\mathrm{chir}\,R(s)$. We estimate them uniformly.

Let $l=\lfloor N/64\rfloor$ and choose a box around the marked link containing its neighborhood of graph radius $4l$. In the rooted tree frame of the box all internal link chords are at most $C l/N^2$ by the [open-box plaquette interchanges](open_box_pressure.md) and smooth curvature. The scalar thermal sign can be moved off this contractible box. Compare with the infinite free lattice in this frame, using subscript $\infty$ for free operators. For any input supported at distance at most $l+2$ from the mark, the action of $D$ differs from the free action by at most $C(l/N^2+e^{-c l})$ times the input norm, with the outputs compared locally and the norms of the far tails included. For $R(s)$ the same bound has an extra factor $(1+|s|)^{-1}$. Explicitly, patch the small internal links to identity outside the cube (retaining its original seam outside); the periodic patched Wilson operator differs from the trivial thermal operator in norm by $C l/N^2$ in a common local spin frame, choosing the seam identically in both. Its gap persists. Resolvent comparison gives the claimed perturbation factors for $R$ and the sign. The original and patched operators agree on all paths of length less than $l$ from the selected support. For the sign truncate the usual Wilson binomial expansion; its omitted norm is $C e^{-cl}$. For $R(s)$ use
$$
 R(s)=\frac{H+is}{49+s^2}
       \sum_{j\ge0\ {\rm series}}\left(\frac{49-H^2}{49+s^2}\right)^j .
$$
On real fields here this gives an omitted norm bounded by $C e^{-cl}/(1+|s|)$ for paths longer than $l$, using the uniform gap and $\|H\|\le7$. The trivial periodic field and the infinite free lattice agree on these short paths. Thus the comparison can be made inside the common box after discarding both exponentially small output tails. It uses neither a periodic inverse for the massless infinite-volume overlap nor a uniform fine-field gap for $D$.

The infinite free vector $g_s=D_\infty^{-1}\mathrm{chir}\,R_\infty(s)\delta_y$ is well-defined in $\ell^2$, with
$$
 |g_s(x)|\le\frac{C}{(1+|s|)(1+|x-y|)^3},\qquad
 \|\mathbf1_{|x-y|>l}g_s\|_2\le \frac{C}{l(1+|s|)} .
$$
To see this use the Fourier transform on $\mathbb Z^4$. The analytic free overlap symbol has its sole zero at zero momentum, with least singular value at least $c|k|$ there by the [free thermal symbol](smooth_thermal_singular_values.md). Differentiating its inverse yields order-$j$ derivative norm at most $C_j |k|^{-1-j}$ for $0<|k|\le1$. The periodic free Wilson resolvent and its first five derivatives are bounded by $C_j/(1+|s|)$, by the Wilson gap and the resolvent product rule. On a smooth dyadic annulus of radius $a=2^{-n}$ near zero, the inverse Fourier transform of their product is bounded by $C a^3(1+a|x-y|)^{-5}/(1+|s|)$. This follows by integrating by parts five times along a largest coordinate separation, or taking the undifferentiated bound when $a|x-y|\le1$. The smooth remainder away from zero has fifth-order decay. Summation of the annuli above and below $a=(1+|x-y|)^{-1}$ gives the pointwise estimate. The four-dimensional tail sum of its square gives the displayed second estimate. The zero-momentum value on a set of measure zero does not enter this inverse.

Embed the truncation of $g_s$ to radius $l$ about $y$ as $\phi$ in the marked finite box. Under the above comparison,
$$
 \|\mathrm{chir}\,R(s)\delta_y-L\phi\|_2
 \le \frac{C}{1+|s|}\bigl(l/N^2+e^{-c l}+l^{-1}+t\bigr).
$$
In fact outside the truncation the omitted free input has the preceding second norm, $\|D_\infty\|\le1$, and $\|tP\phi\|\le t\|\phi\|$. The short-path comparison applies to both the retained input and the site source. Apply $R(s)L^{-1}$ to this residual and evaluate on either endpoint. Also compare $R(s)\phi$ there to $R_\infty(s)g_s$, using its second-norm bound, the same local comparison and the omitted input tail. Since $t\le C/N$ this proves that each required local block of $R(s)L^{-1}\mathrm{chir}\,R(s)$ differs from its free infinite comparison by at most $C/[N(1+|s|)^2]$, uniformly in the position and direction of the link. The argument allows a globally nontrivial adjoint bundle and the full physical projection in $L$.

In the free comparison the color blocks are scalar multiples of the identity. The first derivative of a fundamental link inserts its traceless adjoint Lie-algebra matrix in the Wilson hop in both orientations. In the local seed frame the accompanying link differs from identity by $O(l/N^2)$. The free local current therefore vanishes by the color trace, and this frame replacement costs at most $C/[N(1+|s|)^2]$ per unit generator. The sign resolvent derivative with the original charge and chirality conventions and integration in $s$ now give
$$
 \left|\partial_e\log\operatorname{Pf}(C[D+tP])\right|_{P\ {\rm fixed}}
 \le C/N
$$
for each single real link direction of generator norm at most one on this smooth seed. This current estimate uses the bounded map from a square-summable residual to a point value and retains the physical massless inverse on its detected lift.

The total generator length for the thin lines is bounded, so the frozen-projection linear term is $O(N^{-1})$. On $|z|=\sqrt d$ the analytic log determinant from the parent trace-norm proof is bounded by $C\sqrt d$. Cauchy's estimate bounds the terms of degree two and higher at $z=1$ by $C/\sqrt d$. Restoring the actual projection costs at most $C_r\sqrt{d/b}$. On the chiral sector the source Pfaffian and the detected reduced coefficient differ by the same positive powers of $t$ and $1+t$ at both endpoints, so their ratios coincide. This proves the claimed unscaled estimate. A measure bound for the neighborhoods of these fields on the full running family remains open.
