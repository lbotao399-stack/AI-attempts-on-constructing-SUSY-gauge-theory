# Two one-slice clover probes with a rational full-cap response margin

At the original Ward spatial momentum $p=0$, take plane $12$ in the [translated clover pairing (3)–(5)](full_current_fixed_band.md). Use only $z=0$ and $z=\hat 3$, with one link transporting the second clover. Denote the limiting four scalar coefficients by $E(0),B(0),E(\hat 3),B(\hat 3)$, with rows labeled by the two probes and columns by the original electric and magnetic currents. Uniformly over $-1/2592\le m\le1/2592$, their determinant obeys
$$
 E(0)B(\hat3)-B(0)E(\hat3)
 \ge\frac{2242670863557116887239277}{1237940039285380274899124224}
 >\frac1{560}.                                                       \tag{1}
$$
This determinant calibrates the two equal-time probes. The physical tuning determinant uses centered time differences at $N/3$.

The two response densities of (5) at $p=0$ have common numerator $6h_1^2h_2^2(\widehat q_1^2+\widehat q_2^2)$. Their denominators are $\Delta$ and $B\sqrt{w(w+4)}$ respectively. They are even in each coordinate. The first probe therefore integrates each density on $[0,\pi]^3$ with measure $d^3q/\pi^3$; the second inserts $\cos q_3$. The [integer certificate](check_nearest_clover_tests.py) encloses the four integrals on $512^3$ equal cells in this octant. In common units of $2^{-45}$ it gives
$$
\begin{array}{c|rr}
 &\mathrm{lower}&\mathrm{upper}\\\hline
 E(0)&10038662750542&10337274672063\\
 B(0)&6457776183114&6660623675433\\
 E(\hat3)&2940692359193&3181727946627\\
 B(\hat3)&2334470629804&2498962565417
\end{array}
$$
Here $w=2\sum_i(1-\cos q_i)$, $s=\sum_i\sin^2q_i$ and $B=1+m+w/2$. On each cell, bound $\Delta^2=[(B-1)^2+s][(B+1)^2+s]$ by positive endpoint products, enclosing $|B-1|$ across its possible zero. For the cell at the origin the electric density is at most $3\sqrt{s}/B$ since the common numerator is at most $6s$ and $\Delta\ge2B\sqrt{s}$. The magnetic density is at most $3\sqrt w/B$ from its denominator and its numerator bound $6w$. Both densities everywhere are below $8$; their values at isolated singular points do not affect the integral. The signed cosine products use the endpoint appropriate to the sign.

All cell bounds are outward rational multiples of $2^{-18}$. Obtain the cosine endpoints by repeated positive half-angle square roots on $[0,\pi/2]$ and reflection onto $[\pi/2,\pi]$. Integer comparisons verify every square-root floor by squaring both consecutive integers. The largest fixed-point product before division is below $4096\cdot2^{36}$ using $B<8$, $s\le3$, $w\le12$ and the rounding slack. Each spatial layer of $512^2$ cell bounds sums below $8\cdot2^{18}\cdot512^2$ in absolute value. Final layer sums and determinants use unbounded integers. These bounds do not require any smoothness at the massless origin.

The four upper endpoints give Frobenius norm less than $3/8$ for the two-by-two response matrix. Its smaller singular value exceeds $(1/560)/(3/8)=1/210$. In the two-order thermal inner product the limiting test Gram divided by $Vg^2$ has diagonal entries $B(0)$ and off-diagonal entries $B(\hat3)$. Indeed the magnetic ordered CAR contains the actual test coefficients at both ends. Its rooted Maxwell limit uses their relative translation: equal offsets give zero difference, unequal offsets give $\pm\hat3$, and the fixed transport tends to the identity after clover clipping. Its largest eigenvalue is $B(0)+B(\hat3)<4/15$ by the same rational endpoints. Testing an arbitrary lower-spin unit source direction against the two probes and using Cauchy–Schwarz thus proves
$$
 \liminf_{N\to\infty}\inf_{|m|\le1/2592,\ |a|^2+|b|^2=1}
 \frac{1}{Vg^2}\!
 \sum_{\substack{r,i,j\\\mathrm{lower\ outputs\ and\ physical\ states}}}
 (w_i+w_j)\left|(aQ^E_r+bQ^B_r)_{ij}\right|^2
 \ \ge\ \frac{(1/210)^2}{4/15}=\frac1{11760}.                       \tag{2}
$$
For each convergent sequence of masses and directions the finite pair responses and their test Gram have the indicated limits, so compactness gives the uniform inequality. The same bound applies to the upper spin by coherent adjunction. By the [uniform unpropagated tail estimate](full_cap_current_columns.md), a common finite band retains at least $g^2/24000$ per spatial volume in either spin for every cap mass and complex direction and sufficiently large cutoffs.

## Original electric–magnetic interference at zero spatial momentum

Let $\nu_{XY}$ be the scalar two-order mass per spatial volume for the original source groups $X,Y\in\{E,B\}$ in either one of the temporal spin projections, at zero spatial momentum. Use the positive spectral inner product with weights $w_i+w_j$, summed over that projection's two spin components; each group contains all three original planes. The test with $z=0$ is precisely the adjoint of one original magnetic plane. Cubic symmetry permutes the three planes and the corresponding Pauli factors together. Therefore along every convergent mass sequence,
$$
 \frac{\operatorname{Re}\nu_{EB}}{g^2}\longrightarrow 3E(0),\qquad
 \frac{\nu_{BB}}{g^2}\longrightarrow 3B(0),\qquad
 \frac32<\frac{E(0)}{B(0)}<\frac{13}8 .                             \tag{3}
$$
The last two inequalities have strict uniform margins by the outward rational entries above. The upper-spin relation gives the same real part after exchanging the thermal orders. In particular for all sufficiently large cutoffs and all cap masses one has $\operatorname{Re}\nu_{EB}>(3/2)\nu_{BB}$ in each temporal spin. Cauchy–Schwarz on the actual two-order spectral measure gives the original physical inequalities
$$
 \nu_{EE}>\frac94\nu_{BB},\qquad
 \nu_{EE}-\nu_{BB}>\frac54\nu_{BB},\qquad
 \nu_{E+B,E+B}>\frac{25}4\nu_{BB}.                                 \tag{4}
$$
These inequalities measure unpropagated electric and magnetic transition weights; their physical-time derivatives retain the energy-dependent weights of the Ward test.

More generally, at $p=0$ let $r(q)=B\sqrt{w(w+4)}/\Delta$ at points of positive magnetic density. For any trigonometric polynomial $d(q)$, weight the translated magnetic probes on each plane with its Fourier coefficients. Their limiting Gram is diagonal in planes by the Pauli trace; on one plane its quadratic form is $\int f_B(q)|d(q)|^2\,d^3q/(2\pi)^3$. Its limiting pairing with a source $(a,b)$ is $\int f_B(q)[a r(q)+b]\overline{d(q)}\,d^3q/(2\pi)^3$. Complete the square in the positive thermal norm of source minus test. Trigonometric polynomials are dense for this finite measure. For fixed nonzero $m$, $r$ is bounded on the torus since $\Delta$ has no zero; at $m=0$, $\Delta^2=[(B-1)^2+s][(B+1)^2+s]$ and $s/|q|^2\to1$, giving $r(q)\to1$ at the origin. Hence the source direction lies in the required square-integrable space for each limiting mass. Optimizing over the test polynomial on each of the three planes yields the full lower form along every sequence $m_N\to m$:
$$
 \liminf_{N\to\infty}\frac{\nu_{aE+bB,aE+bB}}{g^2}
 \ \ge\!
 \sum_{\substack{k<l\\\mathrm{spatial\ planes}}}\!
 \int_{[-\pi,\pi]^3}
    \frac{6h_k^2h_l^2(\widehat q_k^2+\widehat q_l^2)}
         {B\sqrt{w(w+4)}}\,|a r(q)+b|^2\frac{d^3q}{(2\pi)^3}.       \tag{5}
$$
For a purely magnetic current equality follows from its ordered CAR. The common factor $r$ in (5) is the measured electric response to every translated magnetic plane. This lower form keeps their full momentum dependence.
