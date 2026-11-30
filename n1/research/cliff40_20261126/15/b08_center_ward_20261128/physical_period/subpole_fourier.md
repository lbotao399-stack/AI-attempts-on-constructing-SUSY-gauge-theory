# The Fourier mass residual and the physically separated Wilson numerator

Issue #149, Wilson–Majorana B08.3. Li Botao, human operator. OpenAI Codex, calculation. Input 2bb5149. Work on the compatible even tori of the [subpole transfer theorem](subpole_winding.md), $3\mid N$, with the original thermal seam and all physical clover leaves. Let $G_4(0)$ be the massless four-dimensional lattice Green function at the origin in the [published Neumann normalization][neumann]. At $-b/\beta\le m\le0$ for fixed $0\le b<12G_4(0)$, the Fourier matrices at every allowed temporal and spatial momentum satisfy
$$
 \liminf_N\inf_{m,p,\sigma,v}
 \frac{\operatorname{Re}[\sigma v^*\widetilde G_\sigma(p)v]}
      {\mathbb E_{|\mathrm{Pf}|}\operatorname{Tr}(\Phi^*\Phi)}
 \ge \frac18\left(1-\frac{b}{12G_4(0)}\right).                         \tag{1}
$$
Here $v$ is a unit electric–magnetic coefficient vector, $\sigma=\pm1$ is the external temporal spin and $\Phi$ is its normalized spacetime clover with the prescribed spin and momentum phase. The denominator uses the positive absolute vacuum; the numerator uses the signed sea. The [source dictionary](../reviews/physical_matsubara_spin_gram.md#the-original-spacetime-sources) gives the denominator as the expected quadratic clover contact, bounded above and below by positive constants times $g^2$. At $m=-12/(25\beta)$ the right side of (1) exceeds $927/10000$.

The [Wilson polynomial trial](../reviews/full_subpole_fourier_contact.md) extends the contact conclusion to every fixed $b<b_{\rm pole}$ on the compatible tilings. The [divided free response](empirical_fourier.md#a-uniform-contact-coefficient) gives a uniform response-to-contact lower limit of $32/235$. The Neumann argument below supplies a direct fieldwise comparison on its smaller interval.

**The Neumann contact.** Choose $b<b_1<12G_4(0)$. The [canonical real-edge lift][edge] uses the unconstrained internal Neumann marks, a positive diagonal correction on marked sites and the signed all-antiperiodic chessboard bound. Off the marks $W\ge b_1I/\beta$, where $W=\operatorname{Re}D_0$ is the Wilson half-Laplacian. The original Pfaffian there has positive orientation. From the [four unitary Wilson shifts](../reviews/physical_matsubara_spin_gram.md#fieldwise-disk-bound-and-signed-removal),
$$
 D_m^*D_m\le 8W+2mW+m^2I\le 8W,\qquad
 \operatorname{Re}D_m\ge(1-b/b_1)W .
$$
The second inequality in the first chain follows from $2mW+m^2I\le m(2b_1/\beta+m)I\le0$. Congruence by the inverse proves $\operatorname{Re}D_m^{-1}\ge(1-b/b_1)I/8$. The exceptional original two-row comass in signed vacuum units costs $O(\beta e^{-c\beta^2})$ by the lifted estimate, uniformly in the bounded columns of $\Phi$. The exceptional clover contact has the same negligible cost, and the signed and absolute vacuum normalizers have ratio tending to one. Integrate and send $b_1$ upward to the Green coefficient. This proves (1).

**Exact coefficient check.** For momentum $k$ in the Brillouin torus put $s(k)=\tfrac14\sum_{\mu\;\mathrm{axes}}\cos k_\mu$. Then $\widehat k^2=8(1-s(k))$. Symmetry under shifting all four momenta by $\pi$ and monotone convergence of the even expansion give
$$
 12G_4(0)=\tfrac32\sum_{j\ge0\;\mathrm{return\ orders}}p_{2j},\qquad
 p_{2j}=64^{-j}\binom{2j}{j}\sum_{\substack{0\le i\le j\\\mathrm{first\ axis\ pair\ steps}}}
 \binom ji^2\binom{2i}{i}\binom{2j-2i}{j-i}.
$$
Here $p_{2j}$ counts simple symmetric walk returns divided by $8^{2j}$. To return, positive and negative counts on each axis agree. Among the $j$ positive steps choose $i$ on the first pair of axes. The squared multinomial sum for these two axes is $\binom{2i}{i}$, and likewise for the second pair. The remaining binomial places the positive steps. For $s\ge0$, $s^{2j}\le e^{-2j(1-s)}$. Using $1-\cos x\ge 2x^2/\pi^2$ for $|x|\le\pi$ and symmetry for $s<0$ gives $p_{2j}\le2[\sqrt\pi/(2\sqrt j)]^4$. After order $J$ the omitted coefficient is at most $3\pi^2/(16J)$. The [exact count](check_neumann_fourier.py) at $J=256$ gives
$$
 18580167/10^7<12G_4(0)<18652514/10^7 .
$$

**Two physical readouts at the same mass.** For every fixed $0\le b<b_{\rm pole}$ and $0<c<b_{\rm pole}-b$, the [weighted inverse (2)–(3)](subpole_winding.md) also supplies the time-source estimate in the [spin susceptibility proof](../reviews/critical_spin_susceptibility.md#the-actual-negative-test-mass). On unmarked fields use the temporal tent tilt with any strictly larger allowed exponent, so the whole source inverse costs $C_b\beta$. On exceptional fields bound each undivided marked row by its cofactor with the tilt, using the mark moment with at least one prescribed defective cube. Expanding this moment gives $O(e^{-c_b\beta^2})$ after summing the cubes, even with a fixed larger coefficient of the marked volume. Restore the exception for every ordered sheet pair before translating both ends in the unrestricted law. For a one-sheet contact, (3) of the weighted inverse proof and the one-dimensional temporal heat return give $C_b\sqrt\beta$ times the two row norms. The local Maxwell clover second moment applies throughout this strip. Thermal convexity of positive disjoint gaps and the uniform fixed-gap massless limit then give, for each fixed nonnegative integer $j$ and either spin,
$$
 \sum_{\substack{-N/2<l\le N/2\\\mathrm{time\ sheets}}}|l|^j\|G_\sigma(l)\|
       =o_b(\beta^{j+1}g^2),\qquad
 \|G_\sigma(N/3+i)\|=o_b(\beta g^2/N)e^{-c(N/3+i)/\beta}\quad(i=0,\pm1).             \tag{2}
$$
Throughout the strict subpole strip combine the polynomial-trial contact floor with (2) at zero spatial momentum. In the [Fourier fitting identity](../reviews/physical_matsubara_spin_gram.md#negative-test-and-the-fully-periodic-comparison), $h$ denotes the plus-spin full clover correlation and $f$ its electric minus magnetic diagonal. The completely periodic zero-momentum diagonal difference vanishes by hypercubic symmetry. Changing real seams in the centered displacement cell costs a superpolynomial error by the winding bounds, including for contacts, since every changed parity image is at least $N/2$ away. The moments with $j=1,2$ yield $|\operatorname{Im}h|+|\operatorname{Im}f|=o_b(|p|\beta^2g^2)$ and $|\operatorname{Re}f|=o_b(p^2\beta^3g^2)$ at thermal frequency $p$. For every fixed $A>0$ and $0<|p|\le A/\beta^2$, the normalized Fourier determinant divided by $2i\sin(p)|h|^2$ tends uniformly to one and the Fourier fitting quotient is $o_b(p^2\beta^2)$. At $m=-9/(5\beta)$ and $p=\pi/N$, the quotient times $N$ tends to zero while the physical even-to-odd ground energy has lower limit in stiffness units strictly above $8057112/10^7$. Both assertions use the same signed measure.

## Precision at the prescribed separation

Let $t=N/3$, and write $h(t)$ here for the plus-spin full-clover positive correlation in time. If each Fourier coefficient $h(p)$ has an independent complex error of modulus at most $\epsilon|h(p)|$, the largest possible error in the inverse Fourier coefficient is $\epsilon N^{-1}\sum_{p\;\mathrm{thermal\ frequencies}}|h(p)|$. The phases $e^{-ipt}$ attain this bound and opposite frequencies can retain their reality relation. Consequently the componentwise relative condition number obeys
$$
 \liminf_N\frac{\beta}{N}\log
 \frac{\sum_{p\;\mathrm{thermal\ frequencies}}|h(p)|}{N h(t)}
 \ge\frac{b_{\rm pole}-b}{3}
$$
on every fixed $b<b_{\rm pole}$, by the full-strip contact floor, (2), and positivity of the disjoint full norm.

For the numerator itself a real perturbation preserves both complete spin correlations at all separations. For each spin put $d_\sigma=\partial(G_{\sigma,EE}-G_{\sigma,BB})(t)$, using the original centered difference. Subtract $d_\sigma$ from the electric diagonal at $t+1$ and add it at $t-1$. Change the two magnetic entries by the opposite amounts and include their reflected opposite-spin thermal images. The direct and reflected time pairs are disjoint for the prescribed periods. The centered diagonal difference changes from $d_\sigma$ to $-d_\sigma$, so the [two-history identity](positive_mass_spin_order.md#original-two-spin-algebra) changes $P$ to $-P$ exactly. At each frequency the matrix change has norm at most $2|\sin p|(|d_+|+|d_-|)$. Both $d_\sigma$ satisfy (2) up to a fixed factor. The Fourier Hermitian lower bound and fixed-gap limits survive this perturbation with the same limiting constants. This precision calculation concerns independent Fourier data satisfying these symmetries. Identifying data from the actual Wilson measure still requires the separated sign estimate.

[neumann]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_maxwell_neumann_edge.md
[edge]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_canonical_real_edge.md

[Independent scope review](../reviews/subpole_fourier_scope.md)
