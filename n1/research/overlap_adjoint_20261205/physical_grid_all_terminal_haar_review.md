# Independent review of the conditional law of all physical terminal links

Issue #305, input main __af483e68__. I checked [the all-terminal Haar theorem](physical_grid_all_terminal_haar.md), Git blob __d978e60a7115b5f20a953afa946bf730e6bccd4d__, against [the rough period-three calculation](physical_grid_rough_resonance.md), blob __5cb9cbb1929a03b6b5a0e7a926ec628aa9e68b23__, and [the frame moment and source calculation](physical_grid_extended_resonance.md), blob __4117508cdb65f503c553c56ab8a586d9cf2dc5b2__.

### Absolute reference products and the reserved segment

On one intermediate line the initial $\ell-w$ links, the $w-1$ proper suffix prefixes, and the complete product $W$ are independent product Haar coordinates. With $A$ the product of the initial links, set $e^X=A^{-1}WW_0^{-1}A$ using the fixed seed product $W_0$. Conditional on $W,A$, changing $P_i$ to $\bar P_i=e^{-iX/w}P_i$ is Haar translation separately for each prefix. Here $i$ is the integer bond position. Reconstruct by setting $\bar P_w=A^{-1}W_0$. For every $1\le i\le w$ the ratio of successive reconstructed prefixes is
$$
 U_i=\bar P_{i-1}^{-1}e^{X/w}\bar P_{i-1}\bar U_i,\qquad
 \bar U_i=\bar P_{i-1}^{-1}\bar P_i .
$$
In particular $e^X\bar P_w=A^{-1}W$ solves the last fine bond. When all the interpolations are removed the fine reference line has product $W_0$ for *every* $W$ and every forest representative. No continuity of the logarithm at $-1$ is needed because its value will later be frozen, and all Borel choices obey the same norm estimate.

For a positive straight terminal edge, let $B$ be the product of its first $k-1$ forest representatives in order. Terminal-root frames equal one; the reserved last representative is exactly $B^{-1}T$ for the prescribed positive fundamental terminal product $T$. It is a different variable on every positive terminal edge. Replacing those representatives by the terminal products is a Haar translation, also for wrapping edges. The intermediate forest recovers the independent frames at nonterminal vertices from its oriented edge coordinates; the other nonforest coordinates are independent by left and right Haar invariance. Every off-grid fine link and every initial fine link remains in the transverse data. Thus the [full Haar disintegration](physical_grid_haar_transport.md) now leaves both the terminal products and the free frames independent of the stored transverse data. The construction with absolute $W_0$ is essential: dependence of the fine reference on the solved representative would impose a restriction on $T$ when taking the transverse neighborhood.

In the lift of a half-open terminal cell the upper path has coordinate offsets between $0$ and $k-1$, inclusive, at every vertex. A reserved oriented segment connects an offset $k-1$ to the next terminal vertex at $k$ along its line and hence cannot occur; reversing it does not change its endpoints. The same lifted argument applies across a periodic wrap, and the flat spin seam introduces no extra color factor. The collapsed upper product is therefore a deterministic product of nonreserved representatives times the free endpoint rotation. The original physical row uses all the fine links in the lower path; replacing the lower path by the reference incurs the stated $\sqrt{(w+1)/\ell}$ error.

### Bounds with terminal values free

On the stated open transverse set all *absolute-reference* fine links differ by at most $N^{-8}$ from the rough diagonal seed; this condition is independent of every $T$ and every free frame. Telescoping bounds the difference of proper suffix prefixes by $wN^{-8}$. For a common $X$,
$$
 \|\bar P^{-1}e^{X/w}\bar P-P_*^{-1}e^{X/w}P_*\|
 \le 2\|e^{X/w}-1\|\,\|\bar P-P_*\|\le C N^{-8}.
$$
Here $P_*$ is the seed prefix. Thus the fine endpoint differs from its *seed comparison with the actual frozen $X$* by at most $CN^{-8}$ in each link even on a logarithm cut. At the seed the Cartan component of each suffix insertion is constant along the line. Divisibility of $w$ by three therefore tests the mean of the three force classes for the original gauge density and homogeneous Pfaffian. The trace-log remainder costs $Ck^4/(\rho\sqrt w)$ with $\rho=1/k$ and $w=3\lfloor\sqrt b/3\rfloor$. The endpoint link discrepancy adds at most $CV N^{-7}/\rho$ to the log Pfaffian, where $V=N^4$, and at most $C(1+\beta)VN^{-8}$ to the log gauge density. Together with the force and local second derivative bounds these are at most $Ck^{-7}$ since $b\ge k^{48}$. The spectral and weight estimates cited in the manuscript are uniform over all admissible choices of $X$ with norm at most $\pi$, independently of terminal link values and $0\le m\le1$.

At fixed transverse point let $\varepsilon=Ck^{-7}$. For each homogeneous mass the joint vacuum density in $(T,g)$, divided by its value at the same seed, lies in $[e^{-\varepsilon},e^\varepsilon]$ in product Haar coordinates. This gives the joint vacuum total variation estimate directly on normalization. For the top law set
$$
 d=\frac{T_b}{p_0[(1+b^{-1})/2]^{r/2}}-1\ge0,\qquad \delta=C_r k^{-2}.
$$
At each prescribed $T$ the independent angular frame estimate uses the deterministic reference lower maps and the nonreserved upper paths. The actual scaled inverse comparison is uniform in $T$. The conditional vacuum law of the frames can replace frame Haar in the moment bounds with density factor at most $e^{2\varepsilon}$. Consequently the conditional vacuum mean of $d$ is at most $\delta$ at *every* prescribed $T$. Integrating over $T$ with its vacuum law gives the same joint mean bound. Normalized reweighting of the joint vacuum probability by $1+d$ changes it in total variation by at most $\mathbb E_{\rm vac}d/(1+\mathbb E_{\rm vac}d)\le\delta$: it is a mixture of the vacuum probability and a nonnegative excess probability. This verifies the claimed top-law error, including all correlations between terminal links and frames.

Two independent consequences quantify the scope of this last comparison. Integrating the unnormalized density at each $T$ over frames gives a vacuum factor between $e^{-\varepsilon}$ and $e^\varepsilon$ in seed units. For the top insertion it is multiplied, apart from the fixed contact common to all $T$, by a number in $[1,1+\delta]$. Its normalized *terminal marginal* therefore obeys the pointwise bounds
$$
 \frac{e^{-2\varepsilon}}{1+\delta}
 \le\frac{d\mathbb P_{\rm top}(T\mid z)}{d{\rm Haar}(T)}
 \le e^{2\varepsilon}(1+\delta).
$$
These bounds hold for the displayed conditional version, also when prescribing values on the logarithm cut. For the [positive polynomial source-degree law](terminal_filtered_degree_law.md), the degree-zero term is $p_0$ and the total positive-degree weight is $p_0d$ at physical strength (before the common physical contact). Thus at each $T,z$ the chance of positive degree is at most $\delta/(1+\delta)$. At fixed $z$ the *joint* law of $(T,g,\mathrm{degree})$ is within $C\varepsilon+\delta$ in total variation of product Haar on $(T,g)$ times point mass at degree zero, by the same mixture identity. Mixing over any positive-measure transverse subset of $O_N$ preserves these bounds. This does not supply a lower bound on the unrestricted probability of $O_N$.

I accept the pinned manuscript's absolute coordinates, common open transverse set and normalized vacuum and top-source estimates. Signed by OpenAI Codex, independent reviewer __source_review__.
