# Local adjoint clovers for the complete signed Ward integrals

Issue [149](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/149), Wilson–Majorana B08.3. Input `f3d6f009d18e08076d9400348438d0d96288755c`. Take the masses, coupling, signed normalization $Z_m$, single-minor constant $A=e^{2E_N}/(1-2\eta)^2$ and sparse-tilt cost $C(m,g_N)$ of the [unrestricted comparison](separated_center_sources.md). In particular $g_N^2=K_0/\log N$, $b=m+u\ge u/2$. All bounds are uniform over this real mass window.

On a fundamental clover leaf $f$ with minimal corner $x$, take the closed lattice box with vertices $x+[-r-2,r+2]^4$, where $r\ge1$ is integral and $2r+6<N$. Keep exactly the links and plaquettes of this cubical subcomplex. Choose any fundamental lift of its adjoint links. Sum over **every** center link sign on these links using the Wilson weights of the plaquettes wholly inside this box and free boundary. Multiply the reference leaf vector by its mean plaquette sign in this finite sum. A different reference relabels the same finite sum. Thus the resulting fundamental leaf vector depends only on those adjoint links, is gauge covariant at its base, and is independent of the sea mass. This prescription includes the original transports to the distinct clover bases.

In each original one-history row use the product of the two respective local leaf vectors, integrate the complete cofactor over the original adjoint marginal, and form the original two independent ordered products. Write $P^{(r)},\widehat\delta^{(r)}$ for these two raw polynomials. For $r\le (t-8)/2$, with $t=N/3$, the two boxes of a separated Ward pair have disjoint temporal supports. For all sufficiently large physical periods,
$$
\frac{|P-P^{(r)}|+|\widehat\delta-\widehat\delta^{(r)}|}{Z_m^2}
\le C_1 N^6 b^{-2} A^2
\left[(80C(m,g_N)e^{-\beta})^{4t-6}
+\frac{(80C(m,g_N)e^{-\beta})^r}{1-80C(m,g_N)e^{-\beta}}\right].
$$
Here $C_1$ counts the original bounded spin and clover coefficients. The clovers can be calculated by a finite sign sum using only adjoint links in their individual boxes. The remaining adjoint integration still contains the full signed complementary Pfaffians.

## Free boundary without a surface factor

At a fixed full adjoint field sample an original full lift and, independently, the free lift on the box. Use the same reference inside. The difference of their sign cochains on its faces is a coboundary modulo two. Connect two differing faces when they belong to the same three-cube of the box. On each cube all differing faces, if present, belong to one component, and there are an even number of them. Each component thus gives a closed two-cochain on the box. It is exact there because the box contracts to a point.

Consider the difference of the two signs at $f$. If the signs agree it vanishes. If their component misses all boundary faces, extending that component by zero gives a closed cochain on the torus. Every outside cube having a face inside the box meets it in boundary faces only. Each of the six degree-two periods vanishes by translating the coordinate torus off the embedded box in a transverse direction. The extension is therefore exact on the full lattice as well. Multiply the full and the local lifts by link signs inducing these respective coboundaries. The component and all other face disagreements are preserved and the signs at $f$ are interchanged. The product of the two Wilson weights is invariant since all changed faces are shared and their two weights are exchanged. A choice of primitives for each component makes this a measure-preserving involution. Contributions to the difference of the means can consequently arise only from components meeting a boundary face. Every such component through $f$ contains at least $r$ faces, since each step through a common cube moves the minimal face corner by at most one unit in each coordinate.

For the probability cost fix the **actual** lift $U$ and a specific possible complete component $S$ of size $k$ through $f$. On this event every free plaquette in $S$ is the negative of its actual counterpart. Flip the component in the free sample alone using a fixed local primitive. This is an injection on the configurations contributing to the event. Write $E_U(S)$ for the original sum of $1-\tfrac12\operatorname{tr}U_j$ over $j\in S$. The two sample energies on $S$ sum to $2k$, while the flip changes no other face there or elsewhere in the free action. The original free weight divided by the image weight equals $\exp[-2\beta(k-E_U(S))]$. Its conditional event probability satisfies
$$
\Pr(S\text{ is the component}\mid U)
\le\min\{1,e^{-2\beta(k-E_U(S))}\}
\le e^{-\beta k+\beta E_U(S)} .
$$
For any coordinate minor $P_{m,I}$ with $|I|=2l$, integrating the last factor against $W|P_{m,I}|$ removes the couplings of $S$ from the original measure. By the signed sparse-tilt estimate its integral divided by $Z_m$ is at most $b^{-l}A[C(m,g_N)e^{-\beta}]^k$. There are at most $80^{k-1}$ connected $k$-face subsets through $f$. Taking the absolute conditional difference of the two means costs at most two times the sum of these probabilities for $k\ge r$. No field outside the box enters the second sample or this counting argument.

Both one-face means have magnitude at most one, so the error of their product is bounded by the sum of their errors. The separately proved connected two-face bound supplies the power $4t-6$. Summing the physical leaf pairs and telescoping the original ordered histories yields the displayed inequality. The local replacement is independent of $m$, so every fixed mass derivative costs only a polynomial in $V/b$ by the original mass-pair expansion.

## Accuracy on shrinking fractions of the period

For $r=\lceil L N/\log N\rceil$ and any fixed $L>0$, the preceding normalized error has
$$
\limsup_{N\to\infty}\frac1N\log
\sup_{-u/2\le m\le1/2592}
\frac{|P-P^{(r)}|+|\widehat\delta-\widehat\delta^{(r)}|}{Z_m^2}
\le -\frac{4L}{K_0}.
$$
This follows from $C(m,g_N)\le C_{K_0}(\log N)^6$ and $\beta=(4/K_0)\log N$. Choosing $r=\lceil N/\sqrt{\log N}\rceil$ instead makes this upper limit $-\infty$ while $r/N\to0$. The same bounds hold under the [specified high-frequency terminal words](separated_center_sources.md#mass-variation-and-october-measurements). A strict signed margin of size $e^{-cN}$ for the resulting local-clover **adjoint integrals**, for a fixed $c$, would therefore survive localization for $4L/K_0>c$. Their physical signs and determinant margin remain open.

[Independent audit of the boundary flip and signed normalization](reviews/tilted_absolute_sources.md) · [Joint interior signature law, shell counts and contractible loops](reviews/canonical_adjoint_lift.md)
