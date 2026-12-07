# X3: native compensated tail for cold many-cluster patterns and obstruction to uniform Cartan conditioning

All comparison partitions use the original Wilson/f*f gauge law at the prescribed coupling and the original AP overlap. The results bound particular spectral/curvature events under the genuine positive compensation, not their physical massless signed residue. They also give a true counterexample to a field-uniform polynomial Cartan-conditioning comparison. No ambient polynomial partition ratio is proved.

## Genuine spectral tail, uniformly from a moderate physical mass

Let \(k=N,\ 0<u\le N^{-1/2}\), so every mass \(\sqrt j\,u\) appearing in \(G_N(u)\) is within the exact admissible physical mass range. Write \(\Lambda=\log N\), \(\eta=\beta^{-1/30}\), and let \(K(U;u)\) count chiral quaternion units of the actual spectrum (including exact zeros with their genuine multiplicity) with \(\sigma\le u/\sqrt{\Lambda}\). Let \(Z_{G_N(u)}\) denote the true comparison integral. Strip the common gauge scalar exactly as in the verified bulk pressure estimates.

On the actual Wilson energy shell \(\beta E\le A V\) with a fixed sufficiently large A, the established native translated-cell singular estimate gives
\[
 {1\over 4}\sum_i \log\max(\sigma_i^2,\eta^2)
 \le \log p_{\rm free}+ C V\beta^{-2/15}.
\]
Indices \(i\) are complex fine slots. This is a fieldwise **capped** product estimate including exact singular fields, not a statement about the massless vacuum distribution of the field. The comparison scalar obeys \(g_N(\sigma^2)=\sigma^2 h_N(u^2(1-\sigma^2)/\sigma^2)\le\sigma^2+u^2\), including the exact zero. For every actual slot the extra correction above the capped product is therefore at most \(1+u^2/\eta^2\). Its total logarithm is \(O(Vu^2/\eta^2)\le O(N^3\beta^{1/15})\), negligible compared with \(V\alpha\), \(\alpha=\beta^{-1/15}(1+\log\beta)^2\) from the audited true open-box and massless Pf lower. On each of the K ultra units the sharper growing-order factor \(h_N(x)\lesssim1+x/\Lambda\) gives \(g_N(\sigma^2)\le C u^2/\Lambda\), even at exact zero. Four complex slots in a quaternion unit mean \(g_N\) itself, not its square root, is the total Pf factor. Thus their cost relative to the cap is \((C u^2/(\eta^2\Lambda))^K\). On the actual full shell:
\[
 G_N(u)\le p_{\rm free}\exp(CV\alpha)
                 \left(Cu^2/(\eta^2\Lambda)\right)^K .
\]
Here and below constants may be fixed uniformly on the specified mass range, with the canonical positive lower \(Z_0\ge p_{\rm free} Z_{\rm gauge}(\beta)e^{-CV\alpha}\). Since \(Z_{G_N(u)}\ge Z_0\), the same factor bounds the comparison probability of the event \(K\ge k_0\) up to the displayed pressure error. On the discarded energy shell one may instead use \(G_N(u)\le1\) and retain the same low-slot factor (it is now relative to 1 rather than \(\eta^2\)); saving half Wilson damping yields \(e^{-AV/2}Z_{\rm gauge}(\beta/2)\) as the gauge integral. The true pure-gauge half-coupling ratio and \(p_{\rm free}^{-1}\) cost only \(e^{C V}\) in stripped units. Consequently the same tail bound holds across the full ensemble after enlarging constants. This proof works throughout the moderate-to-small mass interval \(u\le N^{-1/2}\), not only at \(1/N\).

In particular
\[
 \mathbb P_{G_N(u)}(K\ge k_0)
 \ \le\ \min\{1,\exp[C V\alpha-k_0(2\log(\eta/u)+\log\Lambda-C)]\}.
\]
Summing its integer tails gives \(\mathbb E_{G_N(u)}K\lesssim V\alpha/(\log(\eta/u)+1)+1\); deep enough u also gives the obvious exponentially small bound once the first-count cost exceeds \(CV\alpha\). At \(u=1/N\) this proves suppression for very high counts \(\gg V\alpha/\log N\) from determinant suppression alone, not for the neutral \(K\asymp N^2\) fixture. The full interpolation sees also modes somewhat above \(u/\sqrt{\Lambda}\); this positive estimate does not yield a polynomial integral of the full near-zero count.

## Exact cold-link entropy for prearranged coherent cluster blocks

Fix J fine links with no two in one elementary plaquette. At each selected link require that **all** its touching fundamental plaquette chords are at most \(\epsilon\le c/\sqrt\beta\). This event accommodates any reference smooth flux pattern with that upper bound on the relevant interior plaquettes; it does not require the reference connection's gauge frames to match. Under the true pure gauge law condition on every other link. The J conditional link densities factor exactly because their touched faces are disjoint. If a selected link's cold constraint is nonempty, use any cold admitted point for its anchor. On a Haar ball of radius \(c'/\sqrt\beta\) about that point, every touched plaquette remains close to identity by triangle inequality. The true Wilson loss per link is bounded by a fixed constant, the original smooth collar is uniformly positive and comparable there, and the normalizing conditional integral is therefore at least \(c\beta^{-3/2}\) times the stripped local central scale. On the cold event, even one chosen incident plaquette confines the selected link to a Haar ball of radius \(C\epsilon\) about its prescribed staple, with volume \(\le C\epsilon^3\); all Wilson/collar factors are bounded by their identity values. Thus, uniformly in the actual surrounding bare gauge field,
\[
 \mathbb P_{\rm gauge,\beta}({\rm cold\ pattern})
       \le [C(\sqrt\beta\,\epsilon)^3]^J .
\]
If there is no admitted cold point the event is empty. The same proof applies at half coupling with adjusted constants, and uses neither analytic gauge coordinates nor a Gaussian small-ball approximation.

Combine this exact gauge entropy with the preceding fieldwise compensated spectral cap:
\[
 \mathbb P_{G_N(u)}({\rm cold\ pattern},\ K\ge k_0)
 \le \exp(CV\alpha+CJ)\,(\sqrt\beta\,\epsilon)^{3J}
       \left(Cu^2/(\eta^2\Lambda)\right)^{k_0}.
\]
There is no uncontrolled additive off-shell term: in the off-shell bound retain the exact small-ball factor under the \(\beta/2\) law and the direct identical low quartet factor relative to the cap 1, saving \(e^{-cV}\) as above. One can add the genuine combinatorial logarithm for a union of specified patterns. For example, in K disjoint predetermined smooth flux cells of side L, one may choose a coloring-separated J comparable to \(K L^4\) internal fine links, with \(\epsilon\asymp L^{-2}\) for that smooth coherent event. The bound is meaningful whenever
\[
 J\log(1/(\sqrt\beta\,\epsilon))+k_0\log(\eta/u) \gg V\alpha .
\]
In particular a tiled flux field's collectively very cold full-volume neighborhoods have exponentially small comparison probability in \(V\log N\) when these gauge-invariant cold constraints persist. Selecting arbitrary cells among a given tiling contributes at most \(K\log(e V/(K L^4))\). This does **not** show that a general rough ultrasoft cluster has such a cold-star pattern; hence this suppression of the coherent prearranged patterns cannot be turned into ambient soft pressure. The distinction between a long cold pattern and a small aggregate action is essential.

On classes admitting the deterministic curvature count \(\#\{\sigma\le s\}\le C V(s^4+N^{-4}+\overline{W_{\rm loc}^2})\), the actual Wilson energy is also at least \(c K-C V(s^4+N^{-4})\) for K microscopic units, by \(V\overline{W_{\rm loc}^2}\le C E\). Reserving a fixed fraction of Wilson damping therefore helps the very high-count/off-shell estimates. It does not overcome bulk entropy for the \(K\asymp N^2\) example, whose total action is below typical extensive thermal energy. The cold-link improvement uses the additional prescribed geometry, not an unjustified replacement of that entropy by a topological action minimum.

## Uniform Cartan conditioning is false on a genuine regular neutral exterior

Take the 16:12 regular neutral \(\pm\)flux fixture with \(L\asymp\sqrt N\), in the diagonal SU(2) subgroup. Append arbitrary four physical coherent Cartan twists by multiplying every direction's links by \(e^{i \vartheta_\mu\sigma_3/N}\). Because all its true links commute, every original fundamental plaquette, Wilson factor and collar value is exactly unchanged (with the usual angular gauge equivalences). The plus/minus self-dual native references' charged opposite gaps remain uniform under **all** such flat phases, and their exponentially local protected projectors and localized trial min–max proof remain uniform. Consequently at least \(cN^2\) true slots have \(\sigma\le C e^{-c\sqrt N}\) for every angle vector, with the same AP spin line and correct neutral index. As in the 16:12 proof choose an analytic shape parameter sufficiently close to the ideal flux that the field is truly regular at angle 0 and the common operator perturbation is below that exponential scale. It is uniform in the four added angles because the physical link perturbations have uniform norm. The resulting angular determinant is analytic and not identically zero, hence regular at almost every angle under any absolutely continuous angular law. The kernel-count lower becomes a positive ultrasoft **regular** count there, not an exploit of exact singular support.

For each of its ultrasoft quaternion units on the regular set, \(x=m^2\rho^2\ge c e^{c\sqrt N}/N^2\) at \(m=1/N\), hence \(h_N(x)\ge c x/\log N\ge e^{c'\sqrt N}\) for large N. Thus uniformly over those actual regular angular directions
\[
 {G_N(1/N)\over p}\ge \exp(c''N^{5/2}).
\]
For any absolutely continuous coherent angular weight giving a positive original denominator, integrating preserves this lower ratio (and any exact singular subset cannot lower it). Therefore a polynomial upper comparison **uniform over arbitrary frozen physical exteriors merely after coherent Cartan angular averaging is false**. This is compatible with the positive results in the flat-toron and finitely-many dynamical layer laws, whose exteriors exclude these coherent magnetic fields. It is also compatible with an ambient polynomial comparison, since such exteriors can be extremely rare—as the independent cold-pattern upper above illustrates on their genuinely prescribed neighborhoods. No ambient conclusion or score change.
