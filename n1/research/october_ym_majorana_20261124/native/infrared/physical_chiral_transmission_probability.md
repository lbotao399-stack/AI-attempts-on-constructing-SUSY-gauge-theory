# A uniform probability for chiral propagation between reflected slabs

Keep either original periodic native massless vacuum, physical period $\ell$, and the real profile $f$ of the [physical reflected chiral mass](physical_reflected_chiral_mass.md). It equals one on $[\eta,\ell/2-\eta]$, where $d=\ell/24$ and $\eta=d/8$. Use either site or link reflection $\theta$, either chirality $\epsilon$, and physical spacing $a=\ell/N\le d/8$ with $3\mid N$. On the invertible support of the vacuum write $K=D_\epsilon^{-1}$ for the chiral physical continuum covariance, and let $P_{\le L}$ project its input onto singular energies at most $L$ for the original physical Dirac operator. Put $L=108\sqrt8/\ell$. Then for every coupling the actual vacuum gives the following simultaneous probability:

$$
\mathbb P_0\!\left\{
 \|\sqrt f\,K\sqrt{f\circ\theta}\|_{\mathrm{op}}
       \ge \frac{\ell}{54\sqrt8},\quad
 \|\sqrt f\,K P_{\le L}\sqrt{f\circ\theta}\|_{\mathrm{op}}
       \ge \frac{\ell}{108\sqrt8}
\right\}\ \ge\ \frac1{192}.                                      \tag{1}
$$

The thresholds are in physical units. In particular (1) applies at $g^2=K_0/\log N$ for every fixed $K_0>0$. It holds conditionally on every positive-probability gauge event invariant under the mesh translations and proper coordinate permutations, and under every reweighting of the invertible law by a nonnegative integrable gauge function with the same symmetries and positive mean.

**Proof.** On each invertible gauge field the [twisted zero-mode cutoff identity](../../../../chiral_pair.md#6-a-cutoff-independent-lower-bound-for-opposite-chiralities) gives

$$
 \sum_{j\;\mathrm{partition\ cubes}}
       \|\mathbf1_{C_j}K\mathbf1_{E_j}\|_{\mathrm{op}}^2
        \ge \frac{\ell^2}{36} .                                    \tag{2}
$$

Here the 81 cubes of side $\ell/3$ cover the torus up to boundaries. Their collars $E_j$ have distances from $C_j$ in $[\ell/12,\ell/4]$. For each cube the twisted unit spinor equals the periodic inverse applied to its cutoff commutator on the core, in a parallel frame for its flat twist there. The derivative of that cutoff is supported in $E_j$ and bounded by $6/\ell$. Summing the spinor's squared core norms gives (2). Thus some core and collar give operator norm at least $\ell/54$.

Every point of this collar has cyclic distance at least $d$ from the core interval on some coordinate circle: the squared torus distance to the product core is the sum of the four squared coordinate distances. Partition the collar measurably by one such coordinate and one side, resolving ties by a fixed order. In centered coordinates the core interval is $[-\ell/6,\ell/6]$; the two possible input intervals in the selected coordinate are $[\ell/6+d,\ell/2]$ and $[-\ell/2,-\ell/6-d]$. The resulting at most eight input pieces are disjoint. For a block row on an orthogonal direct sum its squared operator norm is at most the sum of the squared block norms, by Cauchy–Schwarz. Hence some input piece and the same entire output cube give operator norm at least $\ell/(54\sqrt8)$.

Translate along the selected coordinate. Write $s$ for the translated core center, and $\delta=0$ for a site reflection or $\delta=a$ for a link reflection. The core interval lies in the positive plateau precisely for $\ell/6+\eta\le s\le\ell/3-\eta$. For the positive-side input interval, requiring it to lie in the reflected plateau further imposes $\delta+\ell/3+\eta-d\le s\le\delta+\ell/2-\eta$. Their intersection has length $d-2\eta-\delta$. For the negative-side input the further interval is $\delta+\eta\le s\le\delta+\ell/6+d-\eta$, giving length $d-2\eta+\delta$. Thus in either case at least the fraction $(d-2\eta-\delta-a)/\ell\ge1/48$ of all mesh translations place both whole intervals on their plateaus. The last $a$ allows for the grid endpoints. On each such translate the norm of the smooth slab compression dominates the sharp block norm, by restriction to the cube and input piece.

For every field, therefore, at least $1/192$ of the equally weighted four axis choices and their $N$ temporal translations obey the first lower bound. On each successful placement the omitted input energies have operator norm at most $1/L$ by the spectral theorem and the two multiplication contractions. The triangle inequality gives the second lower bound on the same placements. The original measure is invariant under mesh translations and proper even coordinate permutations, which act transitively on the four positive coordinate axes and preserve chirality. Averaging the fieldwise fraction proves (1) at the prescribed time axis and reflection plane. Conditioning or tilting by the stated symmetries leaves the same argument valid.

In particular the bounded observable

$$
 \min\!\left(1,\frac{(54\sqrt8)^2}{\ell^2}
   \|\sqrt f\,K\sqrt{f\circ\theta}\|_{\mathrm{op}}^2\right)
$$

has original vacuum expectation at least $1/192$. Charge conjugation pairs the singular vectors of these compressions. Thus (1) detects a single quaternionic singular line of the covariance at fixed positive physical separation with positive probability, even when the measurement retains only the specified finite physical energies. Its optimizing rows can depend on both halves of the gauge field. Positivity for all fixed physical source words and a uniform upper bound on the least-quartet inverse moment remain open.

**A fixed raw word and its own reflection.** Fix a positive sequence $H(N)$ growing faster than every power of $N$. There is a single positive-time chiral mass word $\Phi$ comprising finitely many smooth unfiltered transported gluino bilinears, fixed in physical units. For site reflection, write $w_\Phi(U)$ for the coefficient of $(\Theta\Phi)\Phi$ on an invertible field divided by its source-free weight, in the original Majorana normalization. With either native action,

$$
 \liminf_{N\to\infty}\ \inf_{0<g^{-2}\le H(N)^{1/32}}
 \mathbb P_{g,0}\{w_\Phi(U)\ge H(N)^{-1}\}\ \ge\ \frac1{192}.       \tag{3}
$$

The same word works for either chirality upon using its corresponding mass blade. In particular (3) holds simultaneously for every fixed logarithmic coupling parameter. The source rows in (3) are independent of the gauge field apart from the prescribed radial transports. The threshold in (3) tends to zero.

Choose a finite physical ball cover of the positive profile with every closure in the open positive-time half, paired with its reflected cover on the negative side. Use a smooth partition and second cutoff equal to one on each partition support, thickening first by a sufficiently short fixed propagation distance on each side. In every positive ball draw two independent real scalar profile lists with the smooth Gaussian Fourier weights from the [fixed raw quartet comparison](raw_quartet_mass_comparison.md), taking $J(N)=H(N)^{1/8}$. Call the lists $A$ and $B$. Include all output spin and color coordinates at each root in its chiral mass. On the other side use the reflection of $B$. The scalar Fourier distribution can be taken in coordinates reflected along with the cutoffs; the weight is a function of $1-\Delta$ and is unchanged by this isometry. The graded adjoint reverses factor order and exchanges chirality, leaving the conjugate radial transport and the same positive root mass Gram. All profiles, cutoffs and paths are fixed in physical units.

Here is the fieldwise mean estimate for the raw block with sides $A,\Theta B$. For $M_f$ multiplication by $\sqrt f$ and $M_h$ multiplication by $\sqrt{f\circ\theta}$, the fixed compact-propagation cosine average $S$ used in that comparison gives

$$
 M_f^\dagger K M_h=(S M_f)^\dagger K (S M_h),\qquad
 S M_f=B_f T_f,\quad S M_h=B_h T_h,\qquad
 \|T_f\|^2+\|T_h\|^2\le C J(N).
$$

The maps $B_f,B_h$ synthesize the cutoff Fourier modes with the inverse weights in their root frames. The identity follows from finite propagation across the fixed support gap. The factor norm follows by Parseval from polynomial bounds at every fixed Sobolev order on the transported $SM_f,SM_h$ outputs, as established for these original native reconstructions in the cited comparison. Reflection of the cover preserves these bounds. Let $Y(U)$ be half the squared Hilbert–Schmidt norm of the raw covariance from $\Theta B$ to $A$. Independence gives $\mathbb E_{A,B}Y(U)=\|B_f^\dagger K B_h\|_{\rm HS}^2/2$. Thus on the first event of (1) this mean is at least $c_\ell J(N)^{-2}$, uniformly on every invertible field.

At fixed field, conditional on one Gaussian list, $Y$ is a nonnegative quadratic form in the other. Its conditional mean is a nonnegative quadratic form in the conditioning list. The [twice-conditioned Gaussian bound](raw_mixed_quartet_logarithmic.md) gives $\mathbb P_{A,B}\{Y\le s\mathbb E_{A,B}Y\}\le2e^{1/2}s^{1/4}$ whenever that mean is positive. Taking $s=H(N)^{-1/2}$ bounds the chance of $Y<H(N)^{-1}$ on the first event of (1) by $2e^{1/2}H(N)^{-1/8}$ for large $N$.

For any given coupling let the failure mass be the vacuum probability that the first event of (1) holds but $Y<H(N)^{-1}$. Tonelli gives the same last upper bound on its profile mean. Markov's inequality makes the chance of a failure mass above $H(N)^{-1/32}$ at most $2e^{1/2}H(N)^{-3/32}$. At each $N$ use an inverse-coupling grid of mesh at most $N^{-4}$ and cardinality at most $C N^4(1+H(N)^{1/32})$. The union bound over the grid, both actions and chiralities is summable in $N$. Borel–Cantelli now fixes one pair of smooth lists for which every grid failure mass is at most $H(N)^{-1/32}$ for all large $N$. The events used here depend only on the field and cutoff. Since the hard gauge action is between zero and $C N^4$, normalized probabilities at neighboring inverse couplings differ by a multiplicative factor at most $e^{2C}$. Hence the supremum of the failure masses on the whole interval tends to zero.

Take $\Phi$ to be the chiral mass on the combined positive list $(A,B)$. Its squared Wick norm $w_\Phi$ includes the $A,\Theta B$ block $Y$ as one of its nonnegative squared matrix blocks, with the original factor $1/2$. The first event of (1) has vacuum probability at least $1/192$, proving (3). Each invertible contribution is measured under the true massless normalization. The possible balanced-kernel term in the integrated mass pair is nonnegative. Equation (3) gives a positive-probability estimate for a fixed raw reflected pair, with no assumption on the finiteness of a continuum susceptibility.
