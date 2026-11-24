# Connected rough insertions after compact integration

Use the actual first averaged Wilson block with the auxiliary gauge-kernel stiffness set to one as in the connected-response theorem, antiperiodic temporal gluino, all 81 paths, and $|m|\le1/2592$. The compact integral below includes the fine lifted Pfaffian and the forest Haar variables. The retained field and all original sources are external Grassmann generators. The reference expectation $\mathbb E$ is at the fixed real coarse field and zero external sources. Use the weak-coupling interval and the coupled coarse-curvature condition of the [local-center moment estimate, (7)–(9)](../../stage40_locality_20261124/background/analytic_soft_partition.md).

In a complete cell $x$ let $E_x$ be the event that the sum of the 244 squared nonforest compact chords in the tree gauge about the real staircase is at least $g^2r^2$. The event stays fixed when the coarse links are varied. For disjoint nonempty connected cell sets $A_i$, $1\le i\le n$, take scalar fine observables $f_i$ supported there with $|f_i|\le\prod_{x\in A_i}\mathbf1_{E_x}$. Bounded local gauge factors can be included in $f_i$. The cited moment estimate with its constants $t_0,B$ gives, for every selected set of cells $K$,

$$
\mathbb P\left(\bigcap_{x\in K} E_x\right)\le p^{|K|},
\qquad p=(eB)^{244}e^{-2t_0r^2}<1.
$$

This follows by applying exponential Markov to the sum of all chords on $K$. In particular, the same bound applies to each subcollection used in cumulant inversion.

Give varied coarse links, original rows and retained generators the radii of the [moving-window estimate](moving_coarse_window.md), reduced when needed to the original-variable connected expansion's per-coordinate radii. In its notation $c+D<\log2$ and $H=e^{c+D}/(2-e^{c+D})$. In the right coarse chart of the connected kernel response, the moving ratio uses the trace of $(e^{-X}-1)\bar U_0^{-1}M_e$ at each edge; unitarity gives the same coefficient estimate as in the left chart. Here the norm is the sum of absolute Taylor and ordered Grassmann coefficients at these radii. If $\langle\cdot\rangle$ denotes the normalized expectation at those *moving* links and sources, then

$$
\left\|\left\langle\prod_{i\in J} f_i\right\rangle\right\|
\le H\,p^{\sum_{i\in J}|A_i|}.
$$

Indeed the unnormalized numerator is bounded by $e^{c+D}$ times the real event probability. The inverse of the normalizing integral has norm at most $(2-e^{c+D})^{-1}$. These inequalities use the exact kernel ratio and complete Majorana source exponential. Local original-row coefficients must lie in the inherited connected-source algebra. In particular one can use the canonical original site sources, or finite locally supported combinations with their true support.

Define the connected insertion $\kappa(f_1,\ldots,f_n)$ as the coefficient of $z_1\cdots z_n$ in $\log\langle\prod_i(1+z_i f_i)\rangle$. For $n=2$ this is the covariance. Set $z_0=\log(1+1/(2H))$. Cumulant inversion and disjointness give

$$
\|\kappa(f_1,\ldots,f_n)\|
\le n!\,(\log2)\,z_0^{-n}\,p^{\sum_i|A_i|}.                 \tag{1}
$$

For a partition into $k$ nonempty classes the absolute coefficient is $(k-1)!$ and each class supplies one $H$. The exponential generating function of their total weight is $-\log(1-H(e^z-1))$. Its value is $\log2$ at $z=z_0$ and all its coefficients are nonnegative. For two insertions the prefactor in (1) can be sharpened to $H+H^2$.

For the spatial estimate use the original integration coordinates frozen at the same real field as in [the connected kernel response, (2)–(7)](../../stage40_followup_20261124/extraction/original_variable_coarse_response.md). Each $f_i$ then depends only on a connected enlargement $S_i$ of $A_i$ by the finite whitening range, including all actual forest variables needed to evaluate its links. For example one can take the union of a fixed-radius cell ball over the cells of $A_i$; enlarge that radius once to include every endpoint. Write $s_i=|S_i|$ and $M=\max_x\#\{i:x\in S_i\}$. Because the $A_i$ are disjoint, $M$ is bounded by the cardinality of one such cell ball, independently of $n$ and volume. Let $\ell$ be the minimum cardinality of a connected cell set containing all of $\bigcup_i S_i$ on the actual torus.

Use the connected expansion's exponent $b>0$ and give the new mark $z_i$ the radius $b e^{-3bs_i}/(8M)$. Multiplying the physical integral by $1+z_i f_i$ adds one globally bounded weak factor, even on rough fields. All fine-link arguments remain real compact group elements for every real integration coordinate. The total additional rooted weak norm is at most $b/8$. The published complete coarse/source response uses at most $3b/8$, and the two tree inductions there allow total elementary norm up to $b$. With the added factors the connected logarithm has rooted bound $b/2$. Its coefficient containing all new marks must have a connected support containing *every* $S_i$. Taking one root in $S_1$ gives

$$
\|\kappa(f_1,\ldots,f_n)\|
\le \frac b2\left(\frac{8M}{b}\right)^n
             \exp\!\left(3b\sum_i s_i-b\ell\right).         \tag{2}
$$

Both logarithms yield the same mixed coefficient: division by the unmarked physical integral subtracts a term independent of all $z_i$. The fixed scalar prefactors and any external source Gaussian are independent of the $z_i$ as well. Agreement follows in the original finite compact integral before taking the two norm bounds.

Taking the geometric mean of (1) and (2) proves

$$
\|\kappa(f_1,\ldots,f_n)\|
\le
\sqrt{\frac{b\log2}{2}\,n!}
\left(\frac{8M}{bz_0}\right)^{n/2}
e^{-b\ell/2}
\prod_{i=1}^n e^{3bs_i/2}p^{|A_i|/2}.                    \tag{3}
$$

One may increase the event threshold $r$ independently of the fixed whitening change. If $s_i\le v|A_i|$ for the chosen ball volume $v$, then $p\,e^{3bv}<1$ as soon as $2t_0r^2>244\log(eB)+3bv$. This leaves exponential suppression in both the number of forced rough cells and their connected span after integration over **all** compact fine links.

Equation (3) covers arbitrary order in the selected rough insertions and complete coefficient norms on the specified source and coarse radius budget. The hard events use the original real center; varying the events themselves requires an additional estimate. The global coarse/source radius budget, the fixed first-block domain and the later physical interacting input remain limitations for C12.
