# Full terminal-source normalization after integrating a growing fine box

Issue #305, adjoint overlap C14, at original zero bare mass. Li Botao, operator. OpenAI Codex, derivation. Use the [zero-mass marked comparison](charged_fillings_vacuum_units.md) with the same contour, original vacuum density $p$, positive terminal top density $T_b$, and original thermal seam. Let a nonwrapping fine box have $L^4$ elementary four-cubes. Freeze an arbitrary exterior, leaving any subset of its edges variable, with every edge contained in the boundary fixed. Write $E_{\rm box}$ for the sum of the full Wilson deficits of the distinct square faces in the closed box. It includes every varying plaquette with its full coefficient.

Fix $A<\infty$. Assume that the exterior admits a supported reference $U_0$ with $\|D(U_0)^{-1}\|\le AN$, with the marked column bound (1) of the zero-mass comparison on **all** edges of the closed box, and with $E_{\rm box}(U_0)\le c_A L^{-8}/4$. The positive constant $c_A$ below is independent of $L,N$ and the exterior. For $\beta/\log N$ in a fixed compact positive interval and any $L=L_N\ge1$ such that
$$
 L^{12}\log\beta=o(\beta),
$$
the integrals over **all** fillings of this exterior satisfy
$$
 \int T_b\,d\mu_{\beta\mid\mathrm{ext}}
 \ \le\ C_{A,r}\int p\,d\mu_{\beta\mid\mathrm{ext}} .                 \tag{1}
$$
Here the integration is the original conditional product Haar integral including every affected gauge weight. Common unaffected factors cancel; (1) also holds as a raw inequality if they vanish. The right integral is positive when those factors are positive, by the ball estimate below. The constant and large-cutoff bounds are uniform over the allowed exterior class for each such width sequence. In particular any normalized coordinate coefficient of the **complete** terminal source algebra on this fiber is bounded, including bounded fine-link spectators, by the fixed-rank top domination. [Source algebra equivalence](terminal_normalization_equivalence.md)

## A relative gauge with fixed boundary

Choose a spanning tree of the boundary graph by shortest paths to a boundary corner. Its depth is at most $CL$: one can first travel to a corner on the face containing a given point and then along the boundary to the root. Attach every interior vertex by decreasing its first coordinate towards the first-coordinate-zero face, stopping as soon as the boundary is reached. This adds one parent per interior vertex and leaves every tree path of length at most $CL$. Use site gauges given by tree parallel transport to set these tree edges to identity, separately for $V$ and $U_0$. Their gauges agree on the boundary because their root paths there use the identical physical links. The relative transformation of $V$ into the $U_0$ frame therefore equals identity on the boundary and extends by identity outside. It may change some frozen interior links. This transformation is used only to bound a gauge-invariant spectrum, and never as a change of the conditional integration domain.

Each non-tree edge in the tree frame is a based tree loop of length at most $CL$. Such a loop can be filled using at most $C L^2$ elementary faces of the box, with arbitrary parallel transports in the ordered group product. For an explicit filling, replace each boundary step of the loop by its path between the two fixed-order coordinate paths from the root corner to its two ends. Commuting that one signed step past the later coordinate runs, or canceling it with its inverse, costs at most $4L$ elementary faces. All commutations lie in the coordinate box between the root and the endpoints. The coordinate paths cancel along successive loop edges; telescoping the loop holonomies costs the sum of the face chords by unitarity. This construction applies also to loops which revisit an edge.

Set $\epsilon=c_A L^{-8}$. For either input with $E_{\rm box}\le\epsilon$, every included face has chord at most $\sqrt{2\epsilon}$. Hence after the relative gauge, the two fields differ on at most $CL^4$ box links and their maximum chord difference is at most $CL^2\sqrt\epsilon$. Apply (3) of the marked comparison to these endpoints, using the reference bound on the full box. With $V^g$ the relatively gauged field, this gives
$$
 \|D(U_0)^{-1}[D(V^g)-D(U_0)]\|
 \le C A L^4\sqrt\epsilon\le1/2
$$
by fixing $c_A$ small enough. Thus every such $V$ has $\|D(V)^{-1}\|\le2AN$. Its terminal coefficient obeys the ordinary determinant comparison
$$
 T_b(V)/p(V)\le c_b^{r/2}(1+2ANt)^{r/2}\le C_{A,r}.
$$
Only the rank and norm of the actual, possibly changed, terminal projection are used. This bounds the full low-energy integral by the right side of (1).

## Integrate the other fillings

For every admitted $V$, the one-sided trace bound relative to $D(U_0)$ gives $T_b(V)\le p(U_0)\exp[C_A(L^4+r)]$. Restrict the denominator to the ordinary link balls of radius $\beta^{-1/2}$ around the raw reference on all variable edges. Their product Haar cost is at most $CL^4(1+\log\beta)$ in the negative logarithm. The relative vacuum operator norm is at most $C_A L^2/\sqrt\beta<1/2$ eventually and the log Pfaffian cost is at most $C_A L^4/\sqrt\beta$. The affected plaquettes all stay strictly inside the positive collar by decreasing $c_A$ once and increasing the lower cutoff on $\beta$. Their convolution-factor ratios cost at most $C L^4$. The reference-to-ball change in the Wilson exponent is at most $C\sqrt{\beta L^4 E_{\rm box}(U_0)}+CL^4$ by summing the elementary chord errors. Relative to this reference, every filling of energy above $\epsilon$ costs at least $3\epsilon/4$ in Wilson energy, since every face outside the box is fixed. Therefore
$$
 \frac{\displaystyle\int_{E_{\rm box}>\epsilon} T_b\,d\mu_{\beta\mid\mathrm{ext}}}
 {\displaystyle\int p\,d\mu_{\beta\mid\mathrm{ext}}}
 \le \exp\!\left[
 -3c_A\beta/(4L^8)+C_{A,r}(1+L^4\log\beta)
       +C\sqrt{\beta L^4 E_{\rm box}(U_0)}\right].
$$
The last positive term divided by $\beta/L^8$ is at most $C_A L^6/\sqrt\beta$, which tends to zero. The middle term divided by $\beta/L^8$ tends to zero by the width condition. This proves (1), including all outgoing zero modes and all saturation sectors.

The identity-link field and the specified $c_0/N$ neighborhoods of fixed smooth gapped neutral seeds give nonempty open sets of such exteriors. The marked comparison supplies the uniform inverse estimates there, and their box energy is at most $C L^4/N^2\le c_A L^{-8}/4$ eventually. Estimate (1) also holds after integrating both sides over any measurable set of qualifying exteriors. A bound for the complementary exteriors at physical resolution remains the C14 requirement.
