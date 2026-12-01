# Comparing the October gauge law with translated straight links

Issue 85. Li Botao and OpenAI Codex, original fundamental $SU(2)$ transition, input `631d2c14e08846b3c3264005c11ed463d05e5c73`. Fix a fine field $U$, a set $D$ of distinct directed coarse bonds and outgoing stiffness $z\ge0$. Compare the original output on $D$ with the following distribution on coarse gauge orbits. Draw **one** offset from the original October weight. On the translated coarse lattice use straight fine transports of length $L$ on every edge, each with its own original independent outgoing noise. Gauge orbits here identify configurations related by one rotation at each coarse vertex, acting at the two ends of each directed bond.

Call these two orbit laws $K$ and $T$. For probability laws $P,Q$ with densities, write $D_{\rm KL}(P\Vert Q)=\int\log(dP/dQ)\,dP$. With $\bar Q_e$ the roll-averaged quaternion connector for the actual site frames and $\lambda(z)=I_2(z)/I_1(z)$, $\lambda(0)=0$, one has
$$
 \max\{D_{\rm KL}(K\Vert T),D_{\rm KL}(T\Vert K)\}
 \le z\lambda(z)\sum_{e\in D\;\mathrm{bonds}}
              \mathbb E_{\mathrm{frames}}(1-|\bar Q_e|^2).                \tag{1}
$$
The [connector estimate](connector_frame_curvature.md) bounds every term by the lifted fine plaquette prices on the two endpoint patches. It also gives the sum bound independent of the blocking ratio at fixed $J$.

Use probability Haar $dH$ on the unit quaternions, and write $k_A(v)=e^{z v\cdot A}/Z(z)$ for the noise centered at unit $A$. Its normalization is $Z(z)=2I_1(z)/z$, continued by $Z(0)=1$, and its mean is $\lambda(z)A$. Before introducing the tags one has exactly
$$
 D_{\rm KL}(k_A\Vert k_B)
 =z\int v\cdot(A-B)k_A(v)dH(v)
 =z\lambda(z)(1-A\cdot B)
 =D_{\rm KL}(k_B\Vert k_A).
$$
Use the same auxiliary law of the physical site and bond tags and of the extra independent common offset on both sides. The augmented directed divergences add over $D$ conditional on these data. A bond on the selected branch costs $1-|\bar Q_e|$ in mean price; on the sampled branch it costs $1-|\bar Q_e|^2$. Forgetting all auxiliary data decreases either divergence by conditional Jensen. Finally the connector at the drawn offset is exactly the straight fine transport conjugated at its two endpoints by the corresponding physical site frames. Centrality of the noise allows the same change of frame in its law. Passing to gauge orbits removes all these endpoint rotations simultaneously, including at coincident vertices. This proves (1) for the complete joint orbit distribution on $D$.

For one bond and $0<\alpha<1$ the full overlap integral is
$$
 \int k_A(v)^\alpha k_B(v)^{1-\alpha}\,dH(v)
 =\frac{Z\big(z\sqrt{1-2\alpha(1-\alpha)(1-A\cdot B)}\big)}{Z(z)}.
$$
At $\alpha=1/2$ the loss of affinity between the orbit laws is at most one quarter of the right side of (1). Indeed $(a-b)(\log a-\log b)\ge4(\sqrt a-\sqrt b)^2$ for positive scalars, as follows from $\log t\ge 2(t-1)/(t+1)$ for $t\ge1$ applied to the ratio of the square roots. Apply this to each pair of one-link densities. Products multiply affinities, averaging and projection can only increase them.

For the two independent histories in a signed Wilson observable, fix their fine fields first. The divergences of the conditional product orbit laws add, so total variation is bounded by the square root of half the sum of the two right sides of (1), capped at one. For any real coarse test invariant under coarse gauge rotations with the fine fields fixed, its conditional expectation error is then at most this number times its oscillation. Integrating the bound against the absolute value of the fine-field signed mark gives an absolute numerator error; the vacuum factors and the lower margin of the physical Ward products must still be supplied at the same mass. [Independent calculation and power-divergence bounds](thin_offset_channel_review.md)

**Contractible and winding tests on one quantized flux.** For the [verified quantized flux](october_flux_prediction.md) in its deterministic range, straight transports at a fixed offset differ from the predicted field by constant Cartan phases locally, with periodic seam factors related by gauge transformation. On any subgraph whose loops have zero winding, these differences are a site gauge: path integration from a base vertex is independent of the chosen path since every loop has trivial ratio. The central noises transform with that gauge. Thus all gauge-invariant joint readouts on this subgraph have identical laws, at each offset and each stiffness. On the entire torus the two laws can be distinguished.

Take the normalized real trace of a once-winding straight loop in direction 1 at $c_2=0$ on a coarse side $n\ge2$. The predicted transport on that loop is identity; the common-offset straight transport is $g^{-Ln u_2}$. Independent noise on its $n$ distinct directed bonds multiplies each expectation by $\lambda(z)^n$. With $f=4\pi/(Ln)^2$, the difference in expectation is exactly
$$
 \lambda(z)^n\left[1-
    \left(\frac{\sin(\pi/n)}{L\sin(\pi/(Ln))}\right)^J\right]>0
 \qquad(z>0).
$$
Indeed the centered one-roll phases have positive average strictly less than one. Since the test lies in $[-1,1]$, half the square of this displayed difference bounds *each* directed divergence from below by Pinsker's inequality. This example tests both the common-offset convention and the global gauge quotient.
