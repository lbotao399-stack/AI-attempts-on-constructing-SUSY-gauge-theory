# The full signed thermal hierarchy at weak coupling on a fixed four-torus

Li Botao, human operator. OpenAI Codex. Use a fixed periodic four-dimensional gauge lattice with at least three sites per direction, $V$ fine sites, and the original antiperiodic-time Wilson gluino. The physical pure Wilson weight is $e^{-S_W/g^2}$ in product probability Haar. As $g\downarrow0$, its partition obeys, for constants $0<c_V<C_V$,

$$
 c_V g^{9V-3}\log(1/g)\le Z_{\rm gauge}\le C_V g^{9V-3}\log(1/g).
                                                                    \tag{1}
$$

For each bounded Lipschitz gauge-invariant test the normalized pure gauge integral converges to the average of its values at the sixteen central flat holonomies. Its error is at most $C_V\operatorname{Lip}(f)/\log(1/g)$, with the Lipschitz seminorm in a fixed product link metric. The original signed thermal vacuum and every fixed Berezin coefficient obey the corresponding statement (5) below. No selection of Polyakov loops is imposed on the integral. Constants here may depend on the fixed torus.

**Reducing the integral to four holonomies.** Choose a rooted spanning tree within the nonwrapping fundamental box. In its gauge all tree links are identity, and its independent root frames have integrated Haar mass one. The remaining $3V+1$ links are independent Haar coordinates before the Wilson weight. From the root take the four positive straight cycles with holonomies $H_\mu$. For convenience one can choose the tree to include all nonwrapping portions of the four coordinate axes through the root; these paths form a tree and extend to a spanning tree of the box. The four cycle words then equal four individual wrapping links. Define a reference configuration by using $H_\mu$ on every positive link wrapping in its own direction $\mu$, and identity on every other positive link. On each remaining nonforest link write $w_e$ for its matrix times the inverse reference link. Product Haar becomes independent Haar in these $3V-3$ displacements and the four $H_\mu$.

With $|U-I|$ the fundamental operator norm, the following two nonnegative functions bound each other up to positive constants depending only on the torus:

$$
 S_W(U),\qquad
 \sum_{e\ {\rm remaining\ links}}|w_e-I|^2+
 \sum_{\mu<\nu\ {\rm axis\ pairs}}|H_\mu H_\nu-H_\nu H_\mu|^2 .
                                                                    \tag{2}
$$

For the lower bound consider the based edge loop from the root along the tree to the positive edge and back along the tree. In the covering box the tree words never wrap. Its winding equals zero for an internal edge, or the single positive cycle for a wrapping edge. After multiplication by the inverse distinguished cycle in the latter case, the loop is contractible on the torus. Each distinguished two-cycle commutator is also contractible. The plaquette two-skeleton of the four-torus has fundamental group $\mathbb Z^4$: in its integer cover adjacent coordinate steps can be swapped across a square and inverse steps removed. Reducing lifted closed words this way expresses each as a finite product of conjugated elementary plaquette words or inverses. The fundamental chord of the product is bounded by the sum of their chords. Square the inequality and sum over the finitely many required words. Each elementary chord squared equals its contribution to $S_W$ divided by two. Conversely replace every link in a plaquette by its reference link, telescoping the four differences. Each reference plaquette is identity or a commutator of its two wrapping links, up to conjugation and orientation. Squaring and summing proves the other bound. Neither argument assumes that the four $H_\mu$ commute.

For each free $w_e$, normalized Haar integration of $\exp(-c|w_e-I|^2/g^2)$ lies between two positive constants times $g^3$ at fixed $c>0$, by the $SU(2)$ radial Haar density proportional to $\sin^2\theta$. Inserting $|w_e-I|^s$ in its upper bound costs an additional factor $C_s g^s$ for $s>0$. This accounts for $g^{9V-9}$ in (1).

**The logarithm of the four-holonomy integral.** In fundamental quaternion coordinates let $t_\mu$ be the length of the imaginary vector of $H_\mu$. Its density on $[0,1]$ is $4t^2/(\pi\sqrt{1-t^2})$, and its unit direction is independent uniform sphere measure. The commutator chord in (2) is twice the norm of the cross product of the two imaginary vectors. Put $r=\max_\mu t_\mu$. For any fixed positive coefficient in the exponential of minus this commutator energy divided by $g^2$, the four-holonomy integral lies between $c g^6\log(1/g)$ and $C g^6\log(1/g)$. Inserting $r^s$ gives the upper bound $C_s g^6$ for every fixed $s>0$.

In fact $r\le\sqrt g$ has Haar mass at most $Cg^6$. For the remaining upper bound choose the maximizing vector as polar axis and discard all commutators between the other three. Its cosine with each other direction is uniform on $[-1,1]$. The angular integral of $e^{-c(rt/g)^2(1-z^2)}$ is bounded by $C\min(1,g^2/(rt)^2)$ using $1-z^2\ge1-|z|$. The radial integral for each other vector is then bounded by
$$
 C\frac{g^2}{r^2}\int_0^r\frac{dt}{\sqrt{1-t^2}}
 \le C' g^2/r .
$$
Sum over the four possible axes. After cubing this bound the remaining radial integral is at most
$$
 Cg^6\int_{\sqrt g}^1\frac{dr}{r\sqrt{1-r^2}} .
$$
A factor $r^s$ makes its upper bound $C_sg^6$.

For the lower bound take disjoint dyadic shells $R\le t_0<2R$ with $\sqrt g\le R\le1/8$ and unrestricted direction for that vector. This costs at least $cR^3$ of Haar volume. For each other vector take $R/2\le t_\nu\le R$ and directions within chord $g/(4R^2)$ of the first unit direction. Each has Haar mass at least $cR^3(g/R^2)^2$. Every cross product has magnitude at most $Cg$ there, including those among the other three vectors. Each shell therefore contributes at least $c g^6$. The number of shells is bounded below by $c'\log(1/g)$ for all sufficiently small $g$. This proves (1) and, in the true normalized gauge law, proves
$$
 \mathbb E r^s\le C_{V,s}/\log(1/g),\qquad
 \mathbb E |w_e-I|^s\le C_{V,s}g^s.                                \tag{3}
$$

Choose the nearer of $I,-I$ to each $H_\mu$. Their fundamental chord is at most $\sqrt2\, t_\mu$. Changing a whole parallel wrapping sheet by its center sign preserves every plaquette energy and Haar measure; it interchanges the two signs of that coordinate and leaves all displacements $w_e$ unchanged. Equatorial ties have measure zero. All sixteen nearest centers thus have probability $1/16$ even before the limit. Comparing each tree-gauge link to the corresponding central reference now gives for every gauge-invariant Lipschitz $f$
$$
 \left|\mathbb E_{\rm gauge} f-
    2^{-4}\sum_{z\in\{I,-I\}^4\ {\rm center\ holonomies}} f(z)\right|
 \le C_V\operatorname{Lip}(f)/\log(1/g).                            \tag{4}
$$
Here $f(z)$ is evaluated on the central seam representative. Gauge-covariantly transported tensor components on the tree section satisfy the same bound when their comparison to these representatives is Lipschitz.

**Original signed sources.** Let $P_m$ be the oriented original Wilson–Majorana Pfaffian, and $P_{m,2k}[f]$ any fixed unnormalized $2k$-row complementary minor with gauge-invariant contraction (bounded Lipschitz rows and spectators suffice). On any compact real mass interval these are uniformly Lipschitz in the fine links, as are their mass derivatives of each fixed order for mass-independent rows. This follows directly from their finite polynomial formulas on the compact product, including exact kernels. At every central seam the adjoint shifts are the free thermal shifts. Take $-1\le m\le1$. The common vacuum value $P_m(I)$ is strictly positive throughout this interval: in its momentum symbol a zero would require every $\sin k_\mu=0$ and $m=-\sum_{\mu\ {\rm axes}}(1-\cos k_\mu)$. Thermal time excludes $k_0=0$, and $k_0=\pi$, when present, costs at least two. Positive-mass continuation therefore fixes the sign, with a positive minimum on the full fixed-volume interval. Equations (3)–(4) give $Z_m>0$ for sufficiently small $g$, uniformly in this range, and
$$
 \begin{aligned}
 1\le \frac{Z_{\rm abs}}{Z_m}&\le 1+C_V/\log(1/g),\\
 \left|
 \frac{\int e^{-S_W/g^2}P_{m,2k}[f],dH}{Z_m}
 -
 \frac{2^{-4}\sum_{z\in\{I,-I\}^4\ {\rm center\ holonomies}}P_{m,2k}[f](z)}
      {P_m(I)}
 \right|&\le C_{V,f,k}/\log(1/g).
 \end{aligned}                                                       \tag{5}
$$
The absolute vacuum uses the Lipschitz function $|P_m|$ and the same positive center value. For adjoint-only observables all center terms coincide. For polynomial gauge/source tests, the signed ratio and all its fixed-order mass derivatives converge at the same rate by differentiating finite polynomials and the quotient with denominator uniformly bounded below after the common division by $Z_{\rm gauge}$. This includes bare masses proportional to $-g^2$, at each fixed thermal volume. Neither the exponent nor constants in (1)–(5) allow taking the thermodynamic or physical continuum limit from this proof.

For $q$ static adjoints at fixed spatial sites, the unpinned physical integral inserts the product of the adjoint characters of their temporal Polyakov loops. Its center value is $3^q$. Equation (5) and the [canonical static trace](../signed_window/static_spatial_transfer.md) give $|Z_{\rm static}/Z_T-3^q|\le C_{V,q}/\log(1/g)$ uniformly on the signed transfer interval. Temporal or spatial center signs are invisible in the adjoint representation. A fixed-aspect, increasing-volume bound for that ratio requires an estimate uniform in $V$.
