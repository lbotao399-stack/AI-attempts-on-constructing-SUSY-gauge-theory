# Original signed source weight of magnetic-scale smooth plaquettes at physical running

Let $V=N^4$, $g_N^2=K/\log N$, $K>0$, and $m=-\delta_N$ with $0\le\delta_N\le D/\log N$. Count the unoriented fine plaquettes whose distance to the fundamental center satisfies $\min(\|U_P-I\|,\|U_P+I\|)\le c_0g_N^2$, with $c_0$ fixed. Write $S$ for their number. For every fixed number $k$ of source pairs and all sufficiently large $N$,

$$
 \frac{\mathbb E_{\rm gauge}[F_k\,1_{\{S\ge A V/(\log N\log\log N)\}}]}{\mathbb E_{\rm gauge} P_{-\delta_N}}
       \le 21(\log N)^k\exp[-V/\log N],\qquad A=84(18D+8).                 \tag{1}
$$
Here $F_k$ is the full complementary-minor comass and the denominator is the original signed thermal partition in pure gauge normalization. The threshold applies anywhere on the lattice, allowing the smooth plaquettes to be selected after observing the field. The result covers every polynomially thin uniform link neighborhood, including arbitrary gauge transformations and independent fundamental center flips of every link, of the [constant magnetic examples](magnetic_exponential_low_modes.md). It also covers configurations with no connection to a particular reference field. The original signed weight of non-smooth histories having near-zero fermion pairs remains a separate problem.

## Full one-link small-ball bound under every source comass

The [fine physical source tensor](../signed_window/sign.md) restricted to any quaternion great circle in one fine link is a tensor-valued trigonometric polynomial of degree at most 24 at fixed exterior. This degree follows from the two varied endpoints' 24 Grassmann positions and the quadratic adjoint representation of the link. Fixed inserted unit rows preserve the bound, and $F_k$ is the norm of the whole multilinear coefficient. The Wilson weight at this link is a constant times $w(U)=\exp[t\langle q,U\rangle]$, $0\le t\le6\beta$, in the Euclidean unit-quaternion metric.

Fix a link value $U_*$ with $F_k(U_*)>0$ and set $R=[2\sqrt{1+t}]^{-1}$. On the geodesic $U(u)=U_*\cos u+v\sin u$ at a unit tangent $v$ with $\langle q,v\rangle\ge0$, one has $w(U(u))\ge w(U_*)e^{-tu^2/2}$ for $0\le u\le R$. In $[R/2,R]$ choose 49 disjoint intervals of width $R/(4\cdot49)$ with gaps of at least that width. In each choose a node where the tensor norm is no larger than its interval average. Multiplication by $e^{24iu}$ gives a polynomial of degree at most 48 in $e^{iu}$. In the Lagrange formula evaluating it at $u=0$, each numerator chord is at most $R$ and each denominator chord at least $R/(2\pi\cdot49)$, so the 49 coefficients are bounded by $(2\pi\cdot49)^{48}$. Using the triangle inequality in the comass norm gives

$$
             F_k(U_*)\le \frac{C}{R}\int_{R/2}^R F_k(U(u))\,du .
$$
Integrate over the selected hemisphere of tangent directions, of measure at least $1/2$. Haar radial density is $(2/\pi)\sin^2 u$, bounded below by a constant times $R^2$ on this interval. Including the Wilson factor proves

$$
       \frac{w(U_*)F_k(U_*)}{\int w(U)F_k(U)\,dU}\le C(1+t)^{3/2}.               \tag{2}
$$
This holds whenever the conditional integral is positive, and it controls actual full link density in Haar measure. The constants are independent of mass, volume, rows, and $k$. The Haar measure of any chord ball of radius $r\le1$ is at most $C r^3$. Conditioning on the other three edges, membership of a plaquette in the small set restricts one designated link to the union of two such balls, with the factor two absorbed into $C$. Under the normalized $e^{-\beta E}F_k$ law this conditional probability is therefore at most $p=\min(1,C(1+\beta)^{3/2}r^3)$.

## Counting and signed normalization

The overlap graph of positive plaquettes sharing an edge has degree at most $4\cdot5=20$, so 21 colors suffice to partition them into edge-disjoint sets. In one class, repeatedly condition on the exterior of a designated edge of the next plaquette. All other events in the class are exterior-measurable. Thus any specified subset of $l$ successes costs at most $p^l$. Expanding the positive exponential product gives $\mathbb E_{F_k}e^{sS_j}\le\exp[6V p(e^s-1)]$ for each class count $S_j$. A total of $M$ successes requires some class with at least $M/21$. Consequently

$$
            \mathbb P_{F_k}(S\ge M)\le21\exp[-sM/21+6Vp(e^s-1)].
$$
Put $L=\log N$, $\beta=4L/K$ and $r=c_0K/L$. Then $p\le C_{K,c_0}L^{-3/2}$. With $s=(\log L)/4$ and $M=A V/(L\log L)$ the exponent is at most $-A V/(84L)+C_{K,c_0}V L^{-5/4}$. The [signed positive-transfer comparison](../signed_window/minor_domination.md) at $h=(D+1)/L$ gives

$$
  \frac{\mathbb E_{\rm gauge} F_k}{\mathbb E_{\rm gauge}P_{-\delta_N}}
     \le h^{-k}\left(\frac{1+h}{1-\delta_N}\right)^{6V}
     \le L^k\exp[6(3D+1)V/L]
$$
for all large $N$. Combining the bounds gives (1).

The estimate applies to the entire fixed-source hierarchy with the products of the stated row norms. In particular the two divided clovers and the spatial sink sum of the [separated Ward test](separated_point_split_ward_mass.md) cost only $O(N^3/g_N^2)$ beyond its two-source bound, and fixed mass derivatives of its unnormalized numerator insert the actual higher minors and their finite site sums. On the fixed terminal resolution, the [physical terminal source expansion](../signed_window/complex_physical_sources.md) has at most $6V_j$ extra fine source pairs from the pin. Apply the comass event estimate to each coefficient, and bound the final complex gauge kernels on the fixed tube by $[K_0 e^{\beta(\cosh t-1)}]^{4V_j}$. This grows only polynomially with $N$; the earlier transitions have unit integral after taking the uniform majorant. Thus for fixed $V_j$, fixed tube and fixed finite rows the exponential signed bound survives. The [magnetic fields](magnetic_exponential_low_modes.md) have every fine plaquette chord at most $C g_N^2$. Changing all links by at most $N^{-\alpha}$ changes a plaquette by at most $4N^{-\alpha}$, and gauge transformations and arbitrary individual link center flips preserve its distance to the center. A single fixed larger $c_0$ covers the resulting complete neighborhoods at every sufficiently large $N$.

## Nearly reducible stars with arbitrary plaquette angles

The same signed conclusion holds for counting sites where the six forward adjoint plaquettes have an approximately common invariant color. Let $s_x$ be the smallest singular value of the vertical stack of their six $\operatorname{Ad}U_P-I$ matrices. On $s_x\le c_1g_N^2$, the [private-edge conditional estimate](../signed_window/sign.md) gives probability at most $6[9D(\beta)c_1^2g_N^4/4]^5\le C_{K,c_1}L^{-5}$. It uses the axis of the rotation of largest size at that star and the conditional spherical caps on its other five private edges. It holds under every $F_k$ law, independent of the actual plaquette angles. The forward cubes at two sites have disjoint links if their anchors differ by more than one in cyclic distance on any axis. Their possible overlap graph has degree at most $3^4-1=80$ for any $N\ge3$. Its 81 colors therefore give, with $s=\log L$ and the same signed comparison,

$$
 \frac{\mathbb E_{\rm gauge}[F_k\,1_{\{\#\{x:s_x\le c_1g_N^2\}\ge A' V/(L\log L)\}}]}{\mathbb E_{\rm gauge}P_{-\delta_N}}
       \le 81 L^k e^{-V/L},\qquad A'=81(18D+8).
$$
Indeed the positive class contribution is at most $CVL^{-4}$, while the tail exponent is $-A' V/(81L)$. Every reducible fine field that parallel-transports a real color line **pointwise** (a parallel color vector after gauge transport) has $s_x=0$ everywhere. More generally the estimate applies independently of global reducibility whenever the displayed local count holds. Uniform polynomial link neighborhoods of such fields remain in this exceptional set, even for large Cartan plaquette angles. This gives a signed-measure estimate for collections of nearly Abelian histories beyond the small-center-plaquette example.
