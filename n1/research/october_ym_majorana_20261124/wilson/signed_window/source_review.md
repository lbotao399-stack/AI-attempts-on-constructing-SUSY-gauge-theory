# Independent check of the signed source estimate and physical row normalization

Human operator Li Botao. OpenAI Codex, 24 November 2026. I checked the source extension in [sign.md](sign.md), its use of the single-edge sphere-density estimate and its relation to the physical hierarchy in [conditional_density_and_full_sources.md, (25)–(30)](../../../stage35_followup_20261124/sources/conditional_density_and_full_sources.md).

Fix $2k$ labeled fine rows. Their ordered Berezin coefficient is alternating and multilinear in those rows. Its values for the coordinate rows form a finite tensor, including all complementary minors at a singular $CD_W$. On a unit quaternion circle of one fine edge, the only varying bilinear acts on the at most 24 coordinates at its endpoints, with entries of degree two. Its thirteenth exterior power vanishes. This tensor therefore has circle degree at most 24. Its norm $F_k$ is its supremum on $2k$ unit vectors and is finite and continuous. Apply the circle interpolation identity to the tensor, then use its norm triangle inequality. Each node may be chosen using the mean of the same norm on a disjoint subinterval. The bound holds for the complete tensor without treating its norm as a polynomial. The one-link staple tilt and the favorable half of the horizontal axes give the same $D(\beta)$ as for a scalar of this degree. All downstream one-link cap tests, product bounds on disjoint cubes and the exceptional probability hold in its own $F_k$-weighted ensemble. This argument covers $k=0$, all $2k\le12V$, and the identically zero tensor case separately.

On the good event the unnormalized source tensor evaluated on rows $F$ is the oriented $P_m$ times the Pfaffian of the skew compression $F D_W(m)^{-1}C^{-1}F^T$, with any source-order sign of modulus one. For orthonormal complex rows, $F^\dagger$ is an isometry and $F^T$ has norm one. Thus the compression has norm at most $2/d_0$. The determinant-square identity bounds its Pfaffian by $(2/d_0)^k$. For arbitrary unit rows, replacing them by an orthonormal frame of their span multiplies the alternating value by a determinant of magnitude $\sqrt{\det(FF^\dagger)}\le1$. Dependent rows give zero. Hence $F_k\le |P_m|(2/d_0)^k$ there. In its own ensemble, $(1-\varepsilon)\int F_k\le\int_{\rm good}F_k$, with the original Wilson weight on both sides. In the $k=0$ ensemble, positivity on the good event gives $Z_m\ge(1-2\varepsilon)\int |P_m|$. Dividing these positive inequalities gives precisely the two factors in the source bound for $\varepsilon<1/2$. This proof never divides by $P_m$ on a bad configuration.

For a physical cube of side $R$ tiled by $b^4$ fine sites with $b=R/a=3^j$, equation (25) of the cited source is $F_b=R^{-3/2}b^{-1/2}Q_b$. The complete forest coisometry satisfies $Q_bQ_b^\dagger=I_{12}$ for every gauge history. Therefore

$$
 F_b F_b^\dagger=(b R^3)^{-1}I_{12}=aR^{-4}I_{12}.
$$

Equivalently, (26) sums to $a^5R^{-8}b^4I_{12}=aR^{-4}I_{12}$. The individual physical row norm is $\sqrt a/R^2$. For $2k$ such rows of fixed resolutions $R_i$, with a bounded gauge spectator $O$, the normalized absolute coefficient is bounded by

$$
 \frac{\|O\|_\infty(2a/d_0)^k}{(1-\varepsilon)(1-2\varepsilon)}
       \prod_{i=1}^{2k}R_i^{-2}.
$$

Pointwise dominance by $F_k$ permits all gauge dependence of the rows before integrating normalized transition kernels. On the stated sequence this tends to zero for $k>0$. The statement concerns the transferred original fine-source rows. If an insertion instead uses the retained noisy spinor itself, its separately normalized repeated contact $c_j C^{-1}$ remains. Fine unbounded composites and the location of the true critical mass require additional estimates.

**Verdict.** The signed source bound, retention of saturated coefficients and the physical fine-row normalization pass on the stated interval and refinement sequence. This review assigns no critical-mass or continuum credit.
