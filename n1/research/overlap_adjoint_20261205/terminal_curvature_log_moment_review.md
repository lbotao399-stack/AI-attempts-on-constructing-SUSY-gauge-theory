# Independent review of the full temporal curvature moment

Issue #305, input main __af483e68__. I checked [the logarithmic curvature and row theorem](terminal_curvature_log_moment.md), Git blob __5c25a9c6a81a13bb3f63e0e94d2581f2e05d5753__, against the [three based faces](three_temporal_faces.md), blob __fe160686fe095ea9ddafb47ced2e8b4e42a51d04__, and the [transported row restriction](terminal_low_mode_visibility.md), blob __9d585c5c9acd054f96b10aba6efcb95c4ff608bf__.

### Full torus and the one-site divergence

For the comparison law of one retained triple use $f=\min(1,\lambda)^{-1}$, with $\lambda$ the least rescaled color displacement. From $\Pr(\lambda<v)\le Cv^2$ one gets $\mathbb E f^s\le1+Cs\int_0^1 v^{1-s}\,dv=1+Cs/(2-s)$ for $0<s<2$. In a temporal sweep omitting layer $\tau$ the retained comparison triples are independent, with the rooted color axes within each triple in the same frame. The original absolute word weight on any nonnegative function of these triples is bounded by $C_Ie^{AV}$ times the comparison integral. Truncation extends this to the powers of $f$. The location of the omitted layer does not enter the absolute comparison constant; rotating the order of the temporal Haar sweep changes neither the input word bound nor the gauge normalization.

With $d\nu=|I|d\mu_\beta/Z_0$, $0<t<2$, and $s=tN/(N-1)$, put $G_\tau=\prod_{x\notin\tau} f(x)^s$. Then
$$
 \int\prod_{x\,{\rm sites}} f(x)^t\,d\nu
 =\int\prod_{\tau\,{\rm layers}}G_\tau^{1/N}\,d\nu
 \le\prod_{\tau\,{\rm layers}}\left(\int G_\tau\,d\nu\right)^{1/N}.
$$
Each site occurs in exactly $N-1$ products. All Hölder factors use the same positive measure, requiring no independence of sweeps under that measure. For fixed $t<2$, eventually $s\le(2+t)/2<2$. Each sweep integral is then bounded by $C_I e^{C_t V}$, with its normalized moment per retained site uniformly bounded. This proves (1) for all sufficiently large $N$ depending on $t$. At a specified fixed site one sweep retaining that site suffices for any exponent strictly below two.

For the lower bound at that site, in an open neighborhood of the identity fine links the thermal massless Pfaffian, collar and unnormalized gauge weight all have a positive lower bound after reducing the neighborhood at this fixed cutoff. Conditional on all other links, independently replace the three $i$-direction fine links based at $x+\hat4$ by the three $4i$ face products based at $x$. Each coordinate changes by unitary Haar translations, so the new measure is product Haar and the identity neighborhood contains a smaller product neighborhood in these coordinates. Keep every other link in its sub-neighborhood. For each of the three faces restrict the fundamental angle to a compact interval strictly between zero and the edge of its identity ball. All axes remain available with uniform angular Haar. Let $R$ bound $2\sqrt\beta|\sin\theta|$ on the three intervals. Leave the first axis unrestricted and require the sine of the angles from the other two axes to it to be at most $\sqrt{v}/(2R)$. These are **two** independent angular caps conditional on the first axis. Each cap has probability at least $v/(8R^2)$ for sufficiently small $v$, by $1-\sqrt{1-y}\ge y/2$. Testing the first axis makes $\lambda\le v/2$. Thus in the true normalized vacuum $\Pr(\lambda<v)\ge c_N v^2$ with $c_N>0$. Integration against $t v^{-t-1}\,dv$ diverges for $t\ge2$, including logarithmically at $t=2$. The lower fieldwise comparison $T_b\ge2^{-r/2}p_0$ transfers divergence to the separately normalized complete top law, whose partition integral is finite and strictly positive at fixed cutoff. This sharp statement concerns a single site; the full-product upper bound above has an $N$-dependent exponent range before taking the specified large-cutoff limit.

### Physical row and Wilson polar estimates

Exponential Markov at $t=1$ gives a common field event $\sum_x\log f(x)\le K V$ with outside absolute word integral at most $C_Ie^{-2V}Z_0$. Thus the set $B$ with $\lambda\le u<1$ has at most $KV/\log(1/u)$ sites. For any translated physical grid, the operator norm $\|Q_b\mathbf1_B\|$ is $\sqrt{\max_C |B\cap C|}/b^2$, where $C$ ranges over its terminal cells. The row map is a contraction on the other sites. The three-loop telescoping estimate gives
$$
 \|\mathbf1_{B^c}\psi\|^2\le(48\beta/u)\langle\psi,L\psi\rangle .
$$
Here each temporal bond is counted six times, each spatial bond twice, the squared loop difference costs a factor four, and the squared bond sum is $2\langle\psi,L\psi\rangle$. Since $\sqrt V/b^2=32^2$, adding the two bounds gives (2). For $u=N^{-1}$ and $A=[N^{-2}(L+N^{-2})^{-1}]^{1/2}$ one has $\|A\|\le1$ and $\|L^{1/2}A\|\le N^{-1}$. Applying (2) to $A\psi$ and squaring the operator norm gives (3). The universal bound $\|Q_b A^2 Q_b^*\|\le1$ permits restoring the exceptional event under either normalized measure. On the stated trajectory $\beta/N$ is bounded by a constant times $1/\log N$, giving the claimed mean rate. Spectral ordering gives $\mathbf1_{\{L\le M/N^2\}}\le(1+M)A^2$ for each $M>0$.

The manuscript's polar identity follows from $H_0=(2D-1)S$ and $L=1+\operatorname{Re}H_0$. For a unit spinor with $\|D\psi\|\le M/N$, normality gives $\|D^*\psi\|=\|D\psi\|$, so the remainder in that identity costs at most $14M/N$. If the same spinor has $\|Q_b\psi\|\ge d>0$, set $u_d=\exp(-4\cdot32^4 K/d^2)$. The first term in (2) equals $d/2$ and hence $\langle\psi,L\psi\rangle\ge a_d/\beta$ where $a_d=u_d d^2/192$. This gives the sign and the constant in the claimed necessary Wilson polar defect.

One can sharpen the remainder for the symmetrized Wilson defect. Put $X=(H_0H_0^*)^{1/2}=\mathrm{chir}\,S\,\mathrm{chir}$. The [exact local Wilson form identity](plaquette_low_mode_count.md) reads
$$
 L=1-\tfrac12(S+X)+2DSD^* .
$$
For the same visible unit spinor and any $s\ge\|D\psi\|$ it follows that $\langle\psi,[1-(S+X)/2]\psi\rangle\ge a_d/\beta-14s^2$. In particular, if $s^2\le a_d/(28\beta)$ the right side is at least $a_d/(2\beta)$. For a spinor of definite chirality $\langle X\rangle=\langle S\rangle$, so this is an individual $S$ estimate on that wider band. More quantitatively let $\tau=a_d/(4\beta)$. The Wilson gap $S\ge1/\sqrt2$ gives $1-S\le\tau+(1-1/\sqrt2)\mathbf1_{\{S<1-\tau\}}$, with the identical inequality for $X$. Under the same bound on $s$ this implies
$$
 \tfrac12\left(\|\mathbf1_{\{S<1-\tau\}}\psi\|^2
              +\|\mathbf1_{\{X<1-\tau\}}\psi\|^2\right)
 \ge\frac{a_d}{4\beta(1-1/\sqrt2)} .
$$
These are necessary conditions for visibility of an actual soft overlap spinor on the retained event. They supply no upper bound on the inverse massless Dirac compression.

I accept (1)–(3), the sharp single-site threshold and the Wilson polar interpretation on their stated domains. The symmetric-defect consequence is independent. Signed by OpenAI Codex, independent reviewer __source_review__.
