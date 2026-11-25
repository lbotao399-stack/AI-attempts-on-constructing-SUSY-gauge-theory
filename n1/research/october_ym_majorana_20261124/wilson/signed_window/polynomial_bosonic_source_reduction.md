# A local bosonic measure for the signed Wilson hierarchy below the odd-energy threshold

Use the cubic torus of side $N$ in links, $\beta=4\log N/K$ at fixed $K>0$, and any fixed strict mass margin in the [planar cap interval](planar_wilson_link_density.md). Let $d$ be the chosen spatial threshold and $h=m+d\ge\eta d$ with fixed $\eta>0$, $d$ bounded above and below by positive multiples of $1/\beta$. Write $D_m$ for the **original** nearest-neighbor Wilson matrix, with the original spin seam, and choose $\Lambda>1$ fixed above its operator norm throughout this mass interval. All matrices below are built from $D_m$ at the unmodified links. Use
$$
        R=\left\lceil(\Lambda/h)(\log N)^2\right\rceil,\qquad
        q=(\Lambda-h)/(\Lambda+h).
$$
There is a positive gauge measure with a translation-invariant real polynomial action of interaction range at most $2R$ fine bonds beyond the original plaquette action. Its degree-$2k$ gluino insertions are Wick polynomials of a range-$(2R+1)$ gauge-covariant kernel. For each fixed $k$, the difference from the actual signed, normalized coefficient has integrated comass smaller than $N^{-p}$ for every fixed $p>0$ at all sufficiently large $N$. The spacetime gauge spectator can be arbitrary of norm at most one. The bound permits row norms of any fixed polynomial growth. At fixed physical side the added range tends to zero.

**A positive upper density on the full original field space.** Let $s_j$ denote one singular amplitude from each Majorana pair of $CD_m$ (with the original charge conjugation matrix $C$). For the original signed Pfaffian and all its absolute complementary comasses $F_k$, define on each field
$$
    W_h=\prod_{j\;\mathrm{Majorana\ pairs}}\max(h,s_j)
        =\max_k h^k F_k.
$$
The identity follows by ordering the amplitudes and deleting exactly those below $h$. The simultaneous pointwise [exterior estimate](arbitrary_time_signed_cofactor.md) gives $W_h\le P_{\rm aux}e^{C_\eta d V_{\rm bad}}$, including on singular fibers. Here $P_{\rm aux}>0$ is used in the estimate only, and $V_{\rm bad}$ counts bad spacetime sites in the spatial-box construction. On the common good event (no bad box on any slice), $D_m$ has real part at least $hI$ and $W_h=P_m=P_{\rm aux}$ with the physical orientation. In the auxiliary law, a specified box of volume $v$ is conditionally bad with probability at most $e^{-c v}$, including all other boxes in its exterior. Therefore the auxiliary expectation of $e^{C_\eta d V_{\rm bad}}$ restricted to at least one bad box is at most
$$
  2\left[\prod_{B\;\mathrm{spacetime\ boxes}}(1+e^{-c|B|/2})-1\right]
     \le C_\eta N^4 e^{-c' L^3},
$$
for all large $N$, where $L$ is a fixed positive multiple of $d^{-1/2}$ up to rounding. For instance expand the product for the exponential, retain the nonempty marked subsets and add the ordinary bad-event probability by the union bound. As $L^3$ grows as a positive multiple of $(\log N)^{3/2}$, this error is smaller than any fixed inverse power. The good-event comparison and $|P_m|\le W_h$ give the same relative partition statement with the true positive signed normalization. The argument applies without conditioning any observables on a good history.

**The gauge action.** Write $X=D_m^\dagger D_m$ and $T_j(\cos t)=\cos(jt)$ for the Chebyshev polynomial of the first kind. For $0\le x\le \Lambda^2$ put $y(x)=(2x-\Lambda^2-h^2)/(\Lambda^2-h^2)$. Set
$$
 p_R(x)=2\log[(\Lambda+h)/2]+2\sum_{\substack{j=1,\ldots,R\\\mathrm{Chebyshev\ series}}}
                 (-1)^{j+1}q^j T_j(y(x))/j .
$$
The identity $x=[(\Lambda+h)/2]^2(1+2q y(x)+q^2)$ gives the log series on the interval $h^2\le x\le \Lambda^2$ by expanding both conjugate factors. There the error is at most $\delta_R=2q^{R+1}/[(R+1)(1-q)]$. Below $h^2$, $-y(x)\ge1$ and $T_j(-y(x))\ge1$; every nonconstant term is negative and at most its endpoint value. Thus $p_R(x)\le\log\max(h^2,x)+\delta_R$ everywhere. The positive local sea factor
$$
                   P_R(U)=\exp[\tfrac14\operatorname{Tr}p_R(X)]
$$
satisfies $P_R\le W_h e^{3N^4\delta_R}$ on every field, and $|\log(P_R/P_m)|\le3N^4\delta_R$ on the common good event. The factor one quarter accounts for both the squared singular values and the Majorana square root, with $12N^4$ components. Since $q^R\le\exp[-2Rh/\Lambda]$, the normalization error and the full variation error of the two *normalized* gauge laws are smaller than every inverse power. In particular no heat-kernel or reference action is substituted for the Wilson gauge term.

The negative logarithm of $P_R$ is a sum of traced diagonal local densities. A term of order $j$ uses only walks of at most $2j$ fine bonds on the original Wilson matrix. At every real configuration $q^j\|T_j(y(X))\|\le1$, since $-y(0)=(q+q^{-1})/2$ and $T_j$ there equals $(q^j+q^{-j})/2$. The local action therefore has norm at most $C'(1+\log R)$ per site, including flagged fields. The terms are gauge invariant and preserve translations and the time seam in the traced walks.

**The original source rows.** Define the real polynomial $b_R$ by
$$
  1-x b_R(x)=\frac{T_R(-y(x))}{T_R(-y(0))}.
$$
The numerator identity at $x=0$ makes $b_R$ a polynomial of degree at most $R-1$. The matrix $b_R(X)D_m^\dagger$ differs from $D_m^{-1}$ by operator norm at most $2 q^R/h$ on the all-good event, by singular-value decomposition. It is bounded on *every* field: for $0\le x\le h^2$, the residual decreases from one, and its absolute derivative there is at most $R/(\Lambda h)$. Indeed $T_R(\cosh t)=\cosh(Rt)$, the maximum derivative is at the upper argument $-y(0)$, and $\sinh t=2\Lambda h/(\Lambda^2-h^2)$ at that argument. Hence $\sqrt x\,|b_R(x)|\le\min(1/\sqrt x,R\sqrt x/(\Lambda h))$ there. Above $h^2$ it is at most $2/h$. The global operator norm is at most $2/h+\sqrt{R/(\Lambda h)}$.

Postmultiply by the inverse of the original unitary charge matrix and antisymmetrize under ordinary transpose. The resulting skew covariance has range at most $2R+1$, and antisymmetrization preserves the norm estimates because the actual inverse Majorana covariance is skew. Take its Wick Pfaffians in the original source order. On a good field, the difference of the degree-$2k$ Pfaffians against unit rows is at most $C_k(2q^R/h) (2/h+\sqrt{R/(\Lambda h)})^{k-1}$ by expanding each pairing and telescoping. Multiplication by the sea density and the preceding relative normalization estimate preserve the claimed error. On the bad event the approximate coefficient is bounded by $C_k(2/h+\sqrt{R/(\Lambda h)})^k P_R$ and the true absolute comass by $h^{-k}W_h$. Both integrated bounds remain smaller than every inverse power of $N$ against the true denominator. Comass here takes the supremum on unit decomposable rows, so the estimates hold uniformly for measurable gauge-dependent rows of the stated norms.

In particular, separate the supports of fixed local gluino words into clusters more than $2R+1$ fine steps apart. In this comparison hierarchy every cross-cluster covariance is identically zero. An odd cluster kills the entire coefficient, even with arbitrary bounded whole-history gauge spectators. If each cluster is even, the source polynomial factors, in its original Grassmann order, into local bosonic functions of the gauge links. The same conclusions hold up to the above error for the normalized signed theory. Any common positive gauge blocking kernels, including the [October kernels](../../october/selected_history_comparison.md), contract this integrated difference through every subsequent depth. This yields a bosonic action with explicit shrinking physical range for the excluded mass interval. The coupling on an interacting supersymmetric critical trajectory still requires its own Ward tuning and scale induction.
