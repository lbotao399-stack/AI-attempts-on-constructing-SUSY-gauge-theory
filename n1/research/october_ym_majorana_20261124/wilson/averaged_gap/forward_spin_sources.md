# The original physical Ward sources in one temporal valence block

Issue 149, task cliff40-15, Wilson–Majorana B08.3.4. Li Botao, human operator. OpenAI Codex calculation on a2c8f9be9c0ad5b084fb0449985bcf4e182d9963. At the positive endpoint $m=1/2592$ use the original mass-dependent vacuum, spatially averaged source, summed sink and antiperiodic gluino. Put $M=\log(1+m)$, $q=e^{-M}$, $u=N/3,N/3\pm1$, $g^2=4/\beta=K/\log N$ with fixed $K>0$ and $3\mid N$. Every ordered electric and magnetic entry in both external spins reduces to the **same block $P_+D_m^{-1}P_+$** with gauge-covariant sources supported in a sublinear spacetime neighborhood of each original clover. The error is exponentially small in the original Gram units as specified below. The missing positive-endpoint estimate is the ordering of these converted source weights at the physical separation. [Physical sign test][sign]

**Two source factors.** In the temporal spin spaces of $P_\pm=(I\pm\gamma_0)/2$ write the original Wilson matrix as
$$
 D_m=\begin{pmatrix}A&B\\ C&H\end{pmatrix},\qquad
 H=(4+m)I-T_0-\tfrac12\sum_{i\;{\rm spatial\ axes}}(T_i+T_i^*).
$$
Here $T_\mu$ evaluates the field at the positive neighbor with the original adjoint link and temporal seam. Each spatial Clifford difference $\gamma_i(T_i-T_i^*)/2$ contributes to $B$ and $C$ by the indicated projections, with $C=-B^*$. The other temporal hop is $-T_0^*$ in $A$. The hopping series for $H^{-1}$ converges in norm since the sum of its hop norms is at most $4/(4+m)<1$. Invertibility of $D_m$ follows from $\operatorname{Re}D_m\ge mI$. Block elimination gives the exact identity, with $R=(A-BH^{-1}C)^{-1}$,
$$
 D_m^{-1}
 =\binom{I}{-H^{-1}C}\,R\,\begin{pmatrix}I&-BH^{-1}\end{pmatrix}
    +\begin{pmatrix}0&0\\0&H^{-1}\end{pmatrix},\qquad
 R=P_+D_m^{-1}P_+\big|_{\operatorname{ran}P_+}.
 \tag{1}
$$
Multiplication on the left by $D_m$ sends the column factor to $(A-BH^{-1}C,0)^{\mathsf T}$ and the last summand to the block column $(BH^{-1},I)^{\mathsf T}$ in the second position. [Original Wilson shifts and blades](../ward_ensemble/ward_sample.py)

For $X=E,B$ and an external spin basis vector $\alpha$ of eigenvalue $\sigma=\pm1$, let $\xi^X_{s,\alpha}$ be the original clover blade applied to $\alpha$ at each spatial site of sheet $s$, divided by $N^{3/2}$. It has valence spin $-\sigma$ for $X=E$ and $\sigma$ for $X=B$. In the [ordered worker][worker] the source carries $N^{-3}$ and the sink is summed. Splitting that scalar equally between the two sheets and taking the adjoint of the anti-Hermitian blade changes the worker's sink sign $-\sigma$ to $+\sigma$. With $x=\xi^X_{u,\alpha}$ and $y=\xi^Y_{0,\alpha}$, write $x_\pm=P_\pm x$, $y_\pm=P_\pm y$. The full ordered entry is the vacuum expectation of the sum over the two external spin states of $\sigma$ times
$$
 \left(x_+^*-x_-^*H^{-1}C\right)R
 \left(y_+-BH^{-1}y_-\right)+x_-^*H^{-1}y_- .                       \tag{2}
$$
In particular the converted sink **column** is $x_+-C^*(H^{-1})^*x_-$. The adjoint acts on the whole conversion. Equation (2) keeps both directed mixed entries. Its last term occurs only for $(\sigma,X,Y)=(+,E,E),(-,B,B)$. The wrapped source-to-sink lift uses the physical antiperiodic sign. [Signed clover normalization](positive_mass_signed_polarization_review.md)

**Local paths and the thermal image.** In the two factors multiplying $R$ in (2), replace $H^{-1}$ by the terms of lengths $0\le k<L$ in
$$
 \frac1{4+m}\sum_{k\ge0\;{\rm hop\ lengths}}
 \left[\frac{T_0+\tfrac12\sum_{i\;{\rm spatial\ axes}}(T_i+T_i^*)}{4+m}\right]^k .
$$
Drop the isolated last term. The resulting integrated matrix is $G^{(L)}_\sigma(u)$, in the same two plane directions as the original $G_\sigma(u)$. Each clover summand is converted using links within spacetime graph distance $L+O(1)$ of its site. The outside spatial difference adds one link and the clover adds at most four. The prescribed spatial sums are retained.

On any fixed field the inverse between two complete time sheets at periodic distance $d$ has operator norm at most $q^d/m$. Indeed the spatial block $I+m+D_s$ has inverse norm at most $q$, the sum of complementary temporal shifts is unitary, and fewer than $d$ temporal hops have zero matrix element between the sheets. Its geometric series from $d$ costs $q^{d+1}/(1-q)=q^d/m$. This applies to $R$ by projection. [Positive-mass temporal expansion][inverse]

A source path with $j_1$ temporal hops moves the support of the column $y_-$ to sheet $-j_1$. A sink path with $j_2$ such hops evaluates the row against sheet $u+j_2$. For $r=j_1+j_2$ with $u+r\le N/2$, the bound on $R$ is $q^{u+r}/m$. At each length $k$ the sum of the path norm bounds with $q^j$ for its $j$ temporal hops is exactly $(3+q)^k/(4+m)^{k+1}$, including the half weight on each of the six signed spatial hops. Write $\rho=(3+q)/(4+m)<1$. A path of length at least $L$ on either side therefore costs at most $C_m q^u\rho^L$, after summing the other side. Identity source factors have zero extra hops, and $\|B\|,\|C\|\le3$.

For the other pairs sum unrestricted spatial steps at fixed $j$. Their positive scalar majorant is
$$
 \sum_{k\ge j\;{\rm hop\ lengths}}
       \binom{k}{j}\frac{3^{k-j}}{(4+m)^{k+1}}
 =q^{j+1}.
$$
For $N/2-u<r<N-u$, one has $r+\operatorname{dist}_N(u+r,0)=N-u$. For $r\ge N-u$, use $q^{r+\operatorname{dist}_N(u+r,0)}\le q^r$. There are at most $r+1$ splits of $r$. The sum on both ranges is at most $C_m N^2q^{N-u}$. In the isolated $H^{-1}$ entry the temporal displacement requires $j=N-u$ modulo $N$, so its bound is at most $q^{N-u+1}/(1-q^N)$. These estimates include all thermal windings.

The [single-sheet clover estimate](positive_mass_temporal_spin_bound.md) gives $\mathbb E\|\xi^X_{s,\alpha}\|^2\le C_m g^2$ at every original sheet. Cauchy–Schwarz on the two original norms supplies the factor $g^2$ before the bounded path operators. The number of external spin and plane entries is fixed. In operator norm,
$$
 \|G_\sigma(u)-G^{(L)}_\sigma(u)\|
 \le C_m g^2\left[q^u\rho^L+N^2q^{N-u}\right].                       \tag{3}
$$

**Physical source units.** Write $\ell=\lfloor\beta^p\rfloor$, $0<p<1/60$. The [full-plane floor](current_fourier_tail_review.md#input-exponents) at all three gaps is
$G_\sigma(u)\succeq c_m g^2q^u\ell^{-6}160^{-(u-\ell)/\ell}I_2$. For any fixed $\epsilon>0$ take
$$
 L=\left\lceil\left(\frac{\log160}{3\log(1/\rho)}+\epsilon\right)
             \frac{N}{\ell}\right\rceil .
$$
Then $L/N\to0$. Taking the norm of (3) conjugated by the original $G_\sigma(u)^{-1/2}$ gives upper logarithmic rate at most $-\epsilon\log(1/\rho)$ at speed $N/\ell$. The thermal-image term has rate $-\infty$ at that speed because $N-2u=N/3+O(1)$.

For the two independent-history numerator $P$ and determinant $\widehat\delta$, make the same conversion in each of the six real rows at their original lags and take their original products. Each unaltered or truncated row in vacuum units is bounded by $C_m g^2 q^{N/3}$ by (3) and the two-sheet estimate. The centered differences use just the two neighboring lags. The product difference thus costs at most $C_m g^4q^{2N/3}(\rho^L+N^2q^{N/3})$ in squared vacuum units. To divide by the **square** of the smaller of the original two spin Gram eigenvalue floors at $N/3$, take $2\log160$ in place of $\log160$ in the choice of $L$. The same strictly negative upper rate follows. Establishing the signed margin of the retained products requires comparing the spatial-difference sources in (2) on the unrestricted field law.

[Exact finite check](check_forward_spin_sources.py) uses the original four-component gamma matrices and four-leaf clovers on a noncommuting binary-tetrahedral link fixture on a $9\times2\times1\times1$ torus. Two prime-field reductions check (1), five polynomial truncations, and 192 ordered spin, plane, origin and lag contractions, including a seam-crossing origin and the spatial normalization. A separate calculation checks 41 rational path weights and 21,978 periodic-distance bounds. The finite fixture tests matrix placement and signs. Estimates (1)–(3) hold analytically on the physical lattice.

[sign]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/positive_mass_spin_order.md
[worker]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/projected_planes.hpp
[inverse]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/positive_endpoint_parity.md
