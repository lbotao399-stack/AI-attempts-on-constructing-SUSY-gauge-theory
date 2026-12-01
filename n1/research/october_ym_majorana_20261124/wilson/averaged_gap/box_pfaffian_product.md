# Positive Majorana sea from overlapping Dirichlet Pfaffians

Issue 149, cliff40-15, Wilson–Majorana B08.3.4. Li Botao, human operator. OpenAI Codex calculation on 42fe0d50040bdbb8381a1a4dd25b5e28e6ea1f45. Fix $m>0$ on the physical $N^4$ torus with its antiperiodic gluino. For each site region $Q$, $P_Q=\operatorname{Pf}(C_QD_{m,Q})/\operatorname{Pf}(C_Q)$ is the oriented Pfaffian of its Dirichlet Wilson matrix. The same symbol with $Q=\Lambda$ denotes the original sea. These weights are positive at every link field by $\operatorname{Re}D_{m,Q}\ge mI$, $\gamma_5$-hermiticity and continuation from large mass. [Charge orientation](../signed_window/sign.md)

**The local factors.** Choose integer $d\ge1$, $2d+3<N$, and $k=\lfloor N/d\rfloor\ge4$. On each periodic axis split the sites into $k$ consecutive disjoint intervals $C_j$ whose lengths differ by at most one, hence lie between $d$ and $2d$. Set $O_j$ to the first $d$ sites of $C_{j+1}$, with cyclic labels, and $B_j=C_j\cup O_j$. Form all rectangles $Q$ by independently choosing $B_j$ or $O_j$ in each of the four coordinates. Let $\varepsilon_Q=(-1)^s$ when $s$ overlap intervals were chosen, counting the labeled rectangles with multiplicity. The positive sea factor is
$$
 \widetilde P=\prod_{Q\;{\rm labeled\ rectangles}}P_Q^{\varepsilon_Q}.
$$
There are $(2k)^4$ factors of at most $(3d)^4$ sites each. All compressed matrices use the original links and spin seam. With $q=4/(4+m)$ and $V=N^4$, on **every** original gauge field
$$
 \left|\log\frac{P_\Lambda}{\widetilde P}\right|
 \le 492V\,\frac{q^{2d+4}}{(2d+4)(1-q)} .                            \tag{1}
$$

**Counting hopping traces.** Write $D_m=(4+m)I-H$. Each directional summand of $H$ is the unitary sum of complementary projected forward and backward shifts. Thus $\|H\|\le4$ and the same bound holds for each site compression $H_Q$. The [massive hopping expansion](../signed_window/positive_mass_pressure_hopping_review.md) with the inherited charge gives
$$
 \log P_Q=6|Q|\log(4+m)-
 \frac12\sum_{n\ge1\;{\rm hopping\ lengths}}
          \frac{\operatorname{Tr}(H_Q^n)}{n(4+m)^n}.
$$
A directed closed walk contributes its ordered spin-color trace, with its antiperiodic sign, to each compression containing all its vertices. For a consecutive set on one coordinate axis of lifted span at most $d$, its signed containment count is one. Indeed choose its first site in its cyclic order and cover the set by the $B_j$ of that site's core. Only a neighboring window can also contain it. The intersection of those two windows is exactly the corresponding $O_j$, and triple overlaps are empty. Subtracting the overlap therefore leaves one. This includes singletons. Since containment of a walk in a rectangle is equivalent to containment of each of its coordinate projections in the chosen interval, the four signed counts multiply. In particular
$$
 \sum_{Q\;{\rm labeled\ rectangles}}\varepsilon_Q|Q|=V.
$$
For $n<N$, each coordinate of a closed walk has zero winding on the integer cover. Its lifted span is at most $\lfloor n/2\rfloor$. Thus every trace through $n=2d+1$ agrees exactly after the signed box sum. At $n=2d+2$, exceeding span $d$ requires that every step be along the same axis. At its consecutive reversal in cyclic order the opposing spin projectors multiply to zero, since both commute with the intervening gauge matrices. At $n=2d+3<N$ the zero-winding lattice has no odd closed walks. This proves agreement through $2d+3$ including the constant term.

The unsigned total of site counts in the factors is at most $(N+2kd)^4\le81V$, by taking the product of the one-axis interval sums. At longer powers use $|\operatorname{Tr}(H_Q^n)|\le12|Q|4^n$ for the *summed operator*, so no absolute estimate of individual long spin paths is needed. Summing the geometric majorant gives (1).

**The joint gauge weight and the two original sources.** Multiply $\widetilde P$ by the unchanged Wilson action weight and product Haar measure. If $\eta$ is the right side of (1), the new normalized gauge density divided by the original one is between $e^{-2\eta}$ and $e^{2\eta}$. Multiplication of both densities by any common nonnegative likelihood with positive integral gives the same normalized comparison. This includes genuine observed October kernels with the same tag and noise law. The global integral with weight $\widetilde P$ supplies its own collar distributions. A fixed grid may break translations. Averaging the unnormalized factor over translations of the grid restores them with the same pointwise bounds. The unobserved vacuum normalization is the same for each translate by translation of links and transport of the spin seam. Averaging the logarithms of the translated factors and exponentiating also obeys (1). This choice gives a translation-invariant sum of local log-Pfaffian terms.

At $m=1/2592$, $u=N/3,N/3\pm1$, let $\ell=\lfloor\beta^p\rfloor$, $0<p<1/60$, $\beta=4\log N/K$, $K>0$. For any fixed $B>0$ choose
$$
 d=\left\lceil\frac{BN}{2\ell\log(1/q)}\right\rceil .
$$
Eventually $d=o(N)$ and (1) gives $\eta\le C_m N^4 e^{-BN/\ell}$. Each original single-history projected plane entry or centered row is bounded fieldwise by $C_m N^3 e^{-MN/3}$, $M=\log(1+m)$, by the temporal inverse bound, the single spatial average and bounded clovers. The [Dirichlet valence construction](tapered_valence_region.md) gives the same bound for its retained point-to-point terms and its independent cutoff error (5). For any bounded fine test of modulus at most one the pure sea replacement changes a normalized row by at most $C_m N^3 e^{-MN/3}(e^{2\eta}-1)$. Two independently normalized histories therefore give an error bounded by a polynomial in $N$ times $e^{-2MN/3-BN/\ell}$ for either original fitting product. Divide also by the square of the smaller of the [two original spin Gram eigenvalue floors](current_fourier_tail_review.md#input-exponents). The upper logarithmic rate at speed $N/\ell$ is
$$
                         -B+\tfrac23\log160.                             \tag{2}
$$
For a single matrix in its own Gram units the coefficient is $-B+\tfrac13\log160$. The same product rate holds if the tapered valence cutoff uses the same $B$. Under a common positive October observation the absolute row bound is still fieldwise, and the [powered-cycle comparison](observed_current_force.md) supplies the Gram floor for its indicated prescribed outputs. The sign of the two retained independent-history products on the physical coupling sequence remains open.

**Comparison with the polynomial gauge law.** The [earlier bosonic reduction](../signed_window/polynomial_bosonic_source_reduction.md) constructs a positive gauge weight using $\exp[\operatorname{Tr}p_R(D_m^\dagger D_m)/4]$ and polynomial Wick insertions. Its strict running-mass result controls normalized signed coefficients by an error smaller than every fixed inverse power, using good-field and complementary-event estimates. At a fixed positive mass the singular gap also allows polynomial trace approximations uniformly on the field space. Formula (1) evaluates ordinary oriented Dirichlet Pfaffians exactly inside explicit boxes. It resums their closed walks to every order and corrects their overlaps by reciprocal positive factors. There are $O_{m,B}(\ell^4)$ such factors and each matrix has $O_{m,B}((N/\ell)^4)$ sites. The Ward readouts may keep their original inverse or the tapered Dirichlet solve. Equation (2) is the error in the exponentially small two-source signal units at physical separation. This calculation uses fixed $m>0$.

The checker verifies 356,966 periodic interval counts. On a $7\times7$ noncommuting adjoint-link test with $d=1$, all five stated hopping coefficients match. The sixth trace differs modulo seven, and a separate calculation of 196 labeled Dirichlet factors gives oriented full-to-box Pfaffian ratio $1+3\cdot7^6$ modulo $7^8$ at formal hopping parameter seven with integer-scaled hops. [Exact replay](check_box_pfaffian_product.py)
