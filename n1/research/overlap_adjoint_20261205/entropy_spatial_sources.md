# Massless spatial limits for measurable local spectators and logarithmically dressed sources

Issue #305, B07/C14. Li Botao (operator), OpenAI Codex (derivation). Keep the even thermal period $N_0$, bare inverse coupling $\beta$ and positive spacing fixed. Let the three spatial periods tend to infinity. In terms of the original massless overlap $D$, use the spectral dressing which multiplies a singular mode of value $s\in(0,1]$ by
$$
 \sqrt{s\,[1+\log(1-\log s)]},
$$
and multiplies a zero mode by zero. This is a continuous bounded function of $|D|=(D^*D)^{1/2}$. For every finite word in these fields and every bounded Borel local gauge spectator there is a **single** spatial subsequence on which the normalized readings converge. Each coefficient of a test row can be a bounded Borel function of finitely many links. The conditional covariance has unbounded essential supremum on the flat thermal test family with its holonomy tending to a cancelling seam. The estimate used for the spatial limit is on its local moments under the integrated vacuum.

### Entropy of the original finite measures

Let $V$ be the number of sites in the finite thermal box and $F=\operatorname{Pf}(CD)$. The [radial lower bound](massless_vacuum_pressure.md) supplies $e^{-6\beta V} Z_0\ge e^{-C(\beta)V}$ with $C(\beta)$ independent of all three spatial periods. Its lower-bound proof works on rectangular tori: the [free anchor](free_anchor.md) gives $F(1_{\rm links})\ge2^{-12V}$ for every even thermal period; the count of links outside a spanning tree is $3V+1$, and all radius, interpolation and collar bounds depend only on $V$ and $\beta$. One may take $\rho=2^{-22}/\sqrt{1+\beta}$ there, and replace $3V+1$ by $4V$ in the lower bound. The pure gauge integral $Z_1$ and the fieldwise shifted vacuum density are bounded above by $e^{6\beta V}$ and one, respectively. In the actual vacuum gauge law $\mathbb P_0$ one has $F>0$ almost surely. Jensen's inequality gives
$$
 \mathbb E_0\operatorname{Tr}(-\log|D|)
 =2\mathbb E_0[-\log F]
 \le2\log\mathbb E_0[1/F]
 \le2\log(Z_1/Z_0)\le2C(\beta)V .                                    \tag{1}
$$
The inequality with $Z_1$ allows open fine components where $F=0$. Translation covariance, including the thermal spin lift, makes the expected site trace equal at every site.

The vacuum law itself has relative entropy at most $C(\beta)V$ with respect to product link Haar probability: its density is at most $e^{C(\beta)V}$. For a fixed finite set of links with initial sites in a spatial cube of side $l$, let $P$ and $H$ be the marginal vacuum and product Haar probabilities on those links. Pack disjoint translates of the cube, using $\prod_{\substack{i=1,2,3\\\mathrm{spatial\ axes}}}\lfloor N_i/l\rfloor$ copies, where $N_i$ are the spatial periods. Entropy relative to a product dominates the sum of the marginal relative entropies: marginalizing decreases relative entropy, and subtracting the sum from the joint entropy relative to Haar gives relative entropy to the product of those marginals. For $N_i\ge2l$, translation invariance consequently gives
$$
 \operatorname{Ent}(P\mid H)\le8C(\beta)N_0 l^3,\qquad
 P(E)\log(1/H(E))\le 8C(\beta)N_0l^3+\log2 .                           \tag{2}
$$
The second inequality is the two-event entropy bound; Haar-null events have zero probability. In particular for each fixed local link dictionary, the vacuum marginals are uniformly absolutely continuous with respect to the same Haar probability.

### Source moments and one subsequence

On invertible fields the ordered two-row covariance of the specified dressing has singular multiplier $h(s)=1+\log(1-\log s)$, by [the charge-conjugate covariance identity](dressed_spatial_subsequence.md). Before the onsite $C^{-1}$ factor its polar phase is unitary and commutes with $h(|D|)$. On singular fields every dressed row annihilates the kernel, and each undivided word vanishes. The Wick expression under the original vacuum thus gives the full reading for these rows even with nontrivial index sectors present. The [flat thermal holonomy](terminal_thermal_holonomy.md) has $s=\sin(\theta/(2N_0))$ arbitrarily close to zero at fixed equal periods, so $h(s)$ is unbounded already on open sets of positive vacuum probability there.

Suppose the $2k$ rows are supported on a fixed set $J$ of sites and have pointwise norm at most one. Let $P_J$ be the coordinate projection there, of rank $12|J|$. Each ordered covariance entry has modulus at most $\operatorname{Tr}(P_J h(|D|))$ by Cauchy–Schwarz after splitting $h$ into square roots on both sides of its commuting phase. The charge factor preserves the site support. Each Pfaffian moment of integer order $p\ge1$ is therefore bounded by
$$
 [(2k-1)!!]^p (12|J|)^{kp-1}\,
 \mathbb E_0\operatorname{Tr}\big[P_Jh(|D|)^{kp}\big].
$$
Here the scalar is the $p$th absolute moment of the conditional $2k$-row Pfaffian. The trace inequality follows by scalar Jensen in the spectral probability induced by $P_J/\operatorname{rank}P_J$. For $y=-\log s\ge0$,
$$
 (1+\log(1+y))^{kp}\le (kp)!\,e(1+y).
$$
This is a term of the exponential series at $1+\log(1+y)$. Translation invariance and (1) now bound the last expected trace by $e(kp)!|J|(12+2C(\beta))$, uniformly in the spatial box. Row norm bounds other than one are restored by multilinearity.

For each fixed coordinate word, its signed gauge marginal on a fixed local link set thus has uniformly bounded total variation. Its variation on an event $E$ is at most the square root of the second-moment bound times $P(E)^{1/2}$. By (2) this tends to zero uniformly with the Haar measure of $E$. Extract diagonally for all finite ordered coordinate words and a countable dense collection of continuous local tests on every finite link set. This gives convergence on all continuous local tests by the variation bound. For a bounded Borel function on any such set, Haar regularity and Lusin's theorem give uniformly bounded continuous tests agreeing with it outside sets of arbitrarily small Haar measure (extend from a compact set by the bounded continuous extension theorem, separately for real and imaginary parts). Uniform absolute continuity gives convergence on that Borel function on the very same subsequence. Products of coefficients of Borel local rows are included as spectators by expanding the finite row supports. Linearity, the original Grassmann products and contacts, gauge invariance and lattice translation identities pass to this common limit. The same reasoning covers mixed words of the logarithmically dressed fields, $D\lambda$ and the threshold fields $|D|^{1/2}\lambda$: in each mixed covariance the singular multiplier is bounded by $h(s)$, and the remaining normal phase commutes with $h$ before the charge factor. The additional bounded scalar multipliers can be kept with that phase as contractions.

The argument bounds every fixed local moment for this unbounded covariance. For two undressed opposite-chirality fields the multiplier may have a pole of order one at $s=0$. Equation (1) controls only its logarithm. The normalized raw source hierarchy and its B02 reflection bound on the same spatial subsequence remain open.
