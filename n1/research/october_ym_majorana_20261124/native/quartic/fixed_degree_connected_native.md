# Every fixed retained Grassmann degree after the native gauge integral

OpenAI Codex, Wilson-route researcher. On the full admissible native fibers of the [first-block quartic theorem](full_native_first_quartic.md), take either gauge action and the same fixed $b,g_0,\delta$. For each integer $n\ge2$, there are $C_n<\infty$ and $\theta_n>0$, independent of the coarse background, periods and $0<g\le g_0$, such that the complete degree-$2n$ coefficient of the connected action obeys
$$
 \sup_{i_1}\sum_{i_2,\ldots,i_{2n}\;\mathrm{all\ retained\ coordinates}}
  e^{\theta_n\operatorname{tree}(i_1,\ldots,i_{2n})}
  \left|\left[-\log\frac{Z(U,\chi)}{Z(U,0)}\right]_{i_1\cdots i_{2n}}\right|
       \le C_n g^2 .                                                \tag{1}
$$
The original averaged quadratic is extracted exactly as in degree four. The theorem allows a common coupling interval for all the individual estimates; the spatial exponent and the coefficient bound depend on $n$.

**Covariance of two products.** Fix one pairing of the $2n$ indices. Let $f_j=(CD)_{x_j y_j}$ be its matrix element with the two specified spin/color components and with anchor $x_j$, and write $d_j=d(x_j,y_j)$. The native gapped inverse gives $|f_j|\le M e^{-\lambda' d_j}$, including coincident sites. On every hybrid the derivative bound in the quartic proof implies
$$
 \|\partial_{\phi_e} f_j\|\le g M e^{-\lambda'd_j/2}
                                 e^{-\lambda'd(x_j,e)/2},
$$
increasing $M$ once if necessary. This follows by applying the triangle inequality to half the sum of the two endpoint distances. For disjoint nonempty subsets $A,B$ of paired labels let $f_A=\prod_{j\in A}f_j$ and define $d(A,B)=\min_{j\in A,k\in B}d(x_j,x_k)$. Leibniz' rule, the uniform fourth site moments and the replica covariance estimate used for (7) there give
$$
 |\operatorname{Cov}(f_A,f_B)|
   \le C |A||B| M_1^{|A|+|B|}g^2
   \exp\!\left[-\ell\left(\sum_{j\in A\cup B}d_j+d(A,B)\right)\right]. \tag{2}
$$
Indeed a derivative choosing $j$ and $k$ leaves the remaining factors bounded by their complete internal-pair decays. The two derivative anchors and the replica connection give a convolution of three exponentials along $x_j,e,e',x_k$. Reserving half of each rate for summing $e,e'$ leaves one volume-independent $\ell>0$, for instance $\min(\lambda',\kappa)/8$ after fixed decorated-site offsets. This derivation also applies to any subsets of $A$ and $B$, with the same constants and with their own internal edges. The bilinear values and all Majorana signs are unchanged.

**The connected moment.** For the partition lattice of the $n$ paired labels, their joint cumulant is
$$
 \sum_{\pi\;\mathrm{set\ partitions}}
  (-1)^{|\pi|-1}(|\pi|-1)!
  \prod_{J\in\pi}\mathbb E\!\left[\prod_{j\in J}f_j\right].
$$
Choose a minimum spanning tree for the anchors and delete a longest edge. Its two nonempty parts $A,B$ have separation equal to that edge length: a strictly shorter cross-edge would replace it to improve the tree. This length is at least the total spanning-tree length divided by $n-1$. Repeated anchors cause no problem, including the case of a tree of length zero. For each partition block replace its moment by the product of its two partial moments on $A$ and $B$, taking an empty moment equal to one. The resulting cumulant vanishes exactly because the two groups have the moments of independent copies. A telescoping difference across partition blocks charges a mixed block via (2); all other moments and partial moments retain the decay of their internal pairs. This gives
$$
 |\operatorname{cum}(f_1,\ldots,f_n)|
 \le C'_n g^2
    \exp\!\left[-\ell\sum_j d_j-
      \frac{\ell}{n-1}\operatorname{MST}(x_1,\ldots,x_n)\right].   \tag{3}
$$
Here one may take $C'_n=C n^3 M_1^n\sum_\pi (|\pi|-1)!$, absorbing fixed offsets. The sum of internal pair lengths plus the anchor spanning tree length connects every one of the $2n$ endpoints, so (3) bounds their shortest-tree-weighted coefficient at rate $\ell/(n-1)$. The finite Grassmann logarithm expands as the ordinary cumulant logarithm of its even quadratic form: for distinct indices, each pairing contributes its joint cumulant multiplied by its pairing sign and $(-1)^{n+1}$, since the quadratic density exponent has a minus sign and the connected action is the negative logarithm. This follows directly by collecting the coefficient of the $2n$ generators in the set-partition formula; ordering both entries in a pair cancels the factors $2^{-n}$ and ordering the $n$ pairs cancels $n!^{-1}$. Repeated Grassmann coordinates vanish, while distinct spin/color coordinates can occupy one position.

For the rooted sum one can take $\theta_n=\ell/[2(n-1)]$. After paying this weight, the remaining shortest tree length is at least $(2n-1)^{-1}\sum_{i>1} d(i_1,i)$: each site lies within the total length of any connecting tree through the root. The resulting $2n-1$ independent exponential sums over sites and the $12^{2n-1}$ coordinate choices are finite uniformly in the torus. Summing the $(2n-1)!!$ pairings proves (1). For $n=2$ this argument recovers the separation estimate for the complete quartic. At degree two the actual mean kernel itself already has the original two-ended exponential bound. The scalar is the full lifted normalization, with the physical retained Pfaffian required on integrating the remaining fields.

**Why this inference loses a common tree exponent.** The replica criterion uses diameter-exponential, polynomial-cardinality bounds for the original interaction supports. Those estimates alone allow a very small term joining many distant marks. For a precise test, take independent symmetric signs $X_x$ at lattice sites of a four-dimensional torus large enough to contain the grid $Y=\{0,k,\ldots,(k-1)k\}^4$ without shortcuts. Tilt their product probability by
$$
 1+e^{-a k^2}\prod_{x\in Y} X_x,\qquad a>0.
$$
This normalized positive weight differs from one by $e^{-ak^2}$. It is one interaction of diameter at most $4k^2$ and cardinality $k^4$, with arbitrarily small total row weight in the replica criterion for a fixed $\kappa<a/4$ at large $k$. Every proper nonempty subset of these signs has zero product mean, while the cumulant of all $k^4$ distinct marks is exactly $e^{-ak^2}$. Their shortest lattice tree has length at least $c k^5$: disjoint radius-$\lfloor k/3\rfloor$ balls about the marks must each be exited by a connected tree. Multiplying by any fixed-radius source factor $r^{k^4}$ and common positive tree weight $e^{\theta\operatorname{tree}(Y)}$ diverges as $k\to\infty$. This also holds with the conventional inverse factorial for summing ordered marks, since all distinct permutations of the same set give identical absolute values. This probability model tests the proposed general inference from diameter control; it is independent of the native action. An all-degree source theorem at a common exponential tree rate needs additional bounds on the shapes or mark content of the actual native factors. Equation (1) leaves the all-degree, all-scale requirement of C11 open.
