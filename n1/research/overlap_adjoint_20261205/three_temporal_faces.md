# Noncommuting temporal plaquettes and extended adjoint spinors in the original vacuum

Issue #305, C14. Input main __af483e688aa8d02af447e4aa864f995092bcb720__. Li Botao, operator. OpenAI Codex, derivation. On the physical thermal lattice of volume $V=N^4$ at $\beta=4\log N/K_0$, use the three positively oriented $4i$ fundamental faces $U_{4i}(x)$ based at the same site $x$. Define their least total squared displacement of a real unit adjoint color, in the original Wilson units, by
$$
 \min_{|v|=1}\ \beta\sum_{\substack{i=1,2,3\\\mathrm{spatial\ axes}}}
           |[1-\operatorname{Ad}U_{4i}(x)]v|^2.
 \tag{1}
$$
Write $J(u)$ for the number of sites where (1) is at most $u$. This reading is invariant under all site gauge transformations. Let $I$ be an original terminal Majorana word of fixed degree with rows of norm at most one, or the massless Pfaffian or the physical top coefficient, and $Z_0$ the unrestricted massless partition function. For some constants $A,C,C_I$ independent of $N,u$, for $0<u\le1$ with $Cu^2<1$ and integer $n>N^3$,
$$
 {1\over Z_0}\int_{\{J(u)\ge n\}}\! |I|\,d\mu_\beta
 \le C_I e^{AV}2^V(Cu^2)^{n-N^3}.
 \tag{2}
$$
Here $d\mu_\beta$ is the actual gauge weight times product fundamental Haar. A gauge spectator bounded by one is allowed. All the bounds use the original fine gauge integral, including histories with zero vacuum Pfaffian.

### A single triple of faces

Under the independent-face comparison in [the temporal Haar sweep](flat_face_source_tail.md), each of the $V-N^3$ retained sites has three independent faces and distinct sites have disjoint triples. In the sweep one may fix the temporal tree first. Common conjugation at a root preserves (1), including its relative angles. For an individual face let $\theta\in[0,\pi]$ be its fundamental eigenangle and $n$ its axis in real adjoint color space. Before restoring the omitted weights, the axis is uniform on the unit sphere and independent of the angle, whose density is proportional to $\sin^2\theta\,e^{-\beta(1-\cos\theta)}$. Axes at central elements can be chosen arbitrarily. Form the real three-vector $a=2\sqrt\beta\sin\theta\,n$. The squared variation of a trial color in (1) for this face is $|a\times v|^2$. In particular the exact statistic is the sum of the squares of the two smaller singular values of the matrix with rows $a^{\mathsf T}$, by diagonalization of its Gram matrix.

For any fixed axis $e$ and radius $s>0$, spherical integration gives
$$
 \Pr\{|a\times e|\le s\mid |a|\}
 =1-\sqrt{1-\min(1,s^2/|a|^2)}
 \le s^2/|a|^2.
$$
The radial inverse-square expectation is bounded uniformly for $\beta\ge1$. Indeed its value is
$$
 {1\over4\beta}\,
 {\int_0^\pi e^{-\beta(1-\cos\theta)}d\theta
 \over\int_0^\pi \sin^2\theta\,e^{-\beta(1-\cos\theta)}d\theta}
 \le C,
$$
by $1-\cos\theta\ge2\theta^2/\pi^2$ in the numerator and the interval $[0,1/\sqrt\beta]$ in the denominator. If (1) is at most $u$, choose the longest of the three vectors and its axis $e$. The minimizing $v$ makes the sine of its unoriented angle to $e$ at most $\sqrt u/|a_{\rm longest}|$. For either other vector, decomposing it along $v$ and perpendicular to $v$ gives $|a\times e|\le2\sqrt u$. Drop the length ordering after picking the longest label and condition only on that vector. Independence and the cap estimate give probability at most $Cu^2$ for the bad triple. Conversely each radial variable lies between two fixed positive constants with probability at least $c$ uniformly in $\beta\ge1$, by restricting $\theta$ to $[1/(2\sqrt\beta),1/\sqrt\beta]$. On those intervals constrain the last two unoriented axes within sine distance $\sqrt{u/8}$ of the first. Their two cap probabilities give a lower bound $cu^2$ and (1) is at most $u$. The lower bound here concerns the independent-face comparison.

At most $N^3$ sites were omitted. A union bound over the selected sites gives the factor $2^V(Cu^2)^{n-N^3}$. Equation (2) of [the absolute source comparison](flat_face_source_tail.md) restores the gauge and complete fermion weights at cost $C_I e^{AV}$ in original massless units. This proves (2). For any fixed $0<\eta<1$ choose a fixed $u>0$ so small that $A+\log2+(\eta/2)\log(Cu^2)<-2$. The gauge integral over $J(u)\ge\eta V$ is then at most $C_I e^{-2V}Z_0$ with its specified insertion. For $u=N^{-\alpha}$, $\alpha>0$, the upper logarithmic rate at speed $V\log N$ is $-2\alpha\eta$ or smaller.

### A deterministic form bound on the retained histories

Use the November covariant Laplacian $L=\sum_{i\ {\rm axes}}[1-(T_i+T_i^*)/2]$, where $T_i$ is the unitary adjoint shift with the original spin seam. Thus $2\langle\psi,L\psi\rangle$ is the sum of squared covariant bond differences of the spinor $\psi$. For each loop, telescope its four transported bond differences. The squared norm at the rooted site is bounded by four times their squared-norm sum. On summing over sites and the three faces, every temporal bond occurs six times and every spatial bond twice. The seam sign cancels on a contractible face. The real symmetric quadratic form (1) has the same minimum on complex colors and on the spin direct sum. Therefore for every spinor and every field,
$$
 {u\over\beta}\sum_{\substack{x\\(1)>u}}\|\psi(x)\|^2
 \le 48\langle\psi,L\psi\rangle.                                      \tag{3}
$$
Fix $0<d\le1$ and apply (2) with $\eta=d^2/4$. Outside a set of absolute source weight at most $C_I e^{-2V}Z_0$, any unit spinor satisfying $\sum_{x\ {\rm sites}}\|\psi(x)\|\ge d\sqrt V$ has
$$
 \langle\psi,L\psi\rangle\ge {u d^2\over192\beta}.                    \tag{4}
$$
Indeed the sites with (1) at most $u$ contribute at most $\sqrt{\eta V}$ to the first norm. Cauchy–Schwarz on the remaining sites gives squared mass at least $d^2/4$. This argument applies simultaneously to every such spinor, including a thermal overlap singular vector chosen after observing the links. The [half-overlap comparison](two_sided_low_mode_count.md) has direction $D^*D\le162L$. Equation (4) leaves the singular value of $D$ free. In particular a bound $\langle\psi,L\psi\rangle\le C(\|D\psi\|^2+N^{-2})$ on an extended singular vector at singular value at most $M/N$ is incompatible with (4) for fixed $C,d,M$ and sufficiently large $N$. An argument requiring that covariant gradient comparison for a physical near-zero mode would have to account for its localization or for the exceptional measure.

At the [period-three resonant reference](physical_grid_rough_resonance.md) all plaquettes share a Cartan axis. On the indicated frame neighborhood only $O(k^4 w)$ fine links may move more than $N^{-8}$ from the commuting reference. At all but $O(k^4 w)$ sites the three faces therefore have (1) at most $C\beta N^{-16}$ by testing the seed axis and telescoping. This property persists under arbitrary fine site gauge transformations. Since $k^4w/V\to0$, (2) bounds the upper logarithmic rate of the integral of any such word on this event by $-32$ in units $V\log N$. Equation (2) also applies to fields with the same local alignments about different axes at every site, independently of their distance from any seed. The physical source normalization on the complementary noncommuting fields remains open.

Signed by OpenAI Codex.
