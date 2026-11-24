# Signed source normalization at every depth and every prescribed terminal gauge field

Human operator Li Botao. OpenAI Codex. Fix the whole terminal gauge configuration and keep the original normalized 81-path transitions at any blocking depth $j\ge1$. Compare two physical functionals: in the first set the terminal spinor to zero, in the second integrate it with its normalized measure. Their finest precisions are respectively $D_W(m)+2Q_{(j)}^\dagger Q_{(j)}/(3^j-1)$ and $D_W(m)$. Each choice below uses its own vacuum partition $Z_m(V)$, conditional on the given gauge field $V$, and the corresponding absolute integral $Z_{\rm abs}(V)$. The first includes the repeated contact normalization. All posterior gauge histories are integrated.

With $\beta=4/g^2$ put $B=(6+2/27)\beta$, $n=49$, and

$$
D=16\pi n(2\pi n)^{n-1}e^{1/2}(1+B)^2,\qquad
d=\min\{2^{-26},(2^{-700}/6)^{1/5}/(9216D)\},\qquad
L=\left\lfloor\frac1{64\sqrt d}\right\rfloor .
$$

Assume each fine period is at least $2L$ and put $e=V_0 2^{-2L^4}$ for the number $V_0$ of original fine sites. If $e<1/2$ and $h=m+d>0$, both choices have positive vacuum partition for every $V$ and satisfy

$$
1\le Z_{\rm abs}(V)/Z_m(V)\le (1-2e)^{-1},\qquad
\frac{\int F_k\,d\mu}{Z_m(V)}
\le \frac{h^{-k}}{(1-e)(1-2e)} .                                   \tag{1}
$$

Here $d\mu$ contains the full positive gauge history weight and, for the pinned choice, its common scalar contact. $F_k$ is the norm of the unnormalized $2k$-row tensor on unit original fine rows at that history. Every bound is independent of depth and of the prescribed, arbitrarily rough, terminal gauge links.

**The conditional density on a mutable fine link.** Fix the first 80-link forests only, with the root frames unchanged. The original source tensor norm is frame invariant, the first average is constant, and every further factor in the repeated pin is independent of the remaining fine links. As in the [cap interpolation proof](../../gauge_running/absolute_variational_sources.md), the full tensor has trigonometric degree at most 24 in a single mutable fine link, including its saturated coefficients. Hold all intermediate links fixed, including $V$ when $j=1$. For moving a fine link through quaternion geodesic length $s$, the log of its remaining scalar weight changes by at most $Bs$. The six Wilson staples cost at most $6\beta s$. Each first-block forest connector is identity and each straight path has three hops. A fine edge occurs in exactly three such paths across all outgoing links, counting possible period coincidences. Each occurrence changes its mean by at most $s/81$. The numerator and its normalized outgoing Haar denominator each cost at most $\beta s/81$ per occurrence: the latter is bounded by comparing its positive integrands at every outgoing group element. All higher gauge factors are fixed.

On a horizontal circle use the [sphere-fiber interpolation](../depth_two/three_leaf_review.md) with interval $[l/2,l]$ for $l=[2(1+B)]^{-1}$. The scalar weight at the evaluation point is at most $e^{1/2}$ times its value anywhere on this interval, for **every** axis. The tensor interpolation cost is $4n(2\pi n)^{n-1}/l$. The normalized radial density $\sin(2u)du\ge(2l/\pi)du$ on the interval. Integrating the stabilizer circle gives a conditional density for the image of any unit adjoint vector bounded by $D$ relative to uniform sphere measure. This applies in either orientation; the constants include the fixed outside multiplications. It applies under the full $F_k$-weighted history law, uniformly in all other variables. If its conditional mass is zero that exterior has zero weight.

**Six private mutable links at the same site.** Take an interior fine site $x$ in a Neumann box. In each axis $\nu$ choose a sign $\xi_\nu$ such that $x_\nu+\xi_\nu$ has offset one or two modulo three. For instance choose $+1$ for offsets zero and one and $-1$ for offset two. Take the six elementary plaquettes at $x$ in these signed directions. For each pair $\mu<\nu$ choose the edge parallel to $\mu$ on the opposite side in direction $\nu$. Its later offset in direction $\nu$ is nonzero, so it is outside the increasing-coordinate tree, regardless of the sign on the $\mu$ edge. The other five plaquette words do not use this link. The six links are distinct. Take $s_x$ to be the smallest singular value of the stack of these six adjoint plaquettes minus identity. The [largest rotation and five sphere caps](sign.md) now give, with $H^2=4096u$, $0<u\le d$,

$$
\Pr_{F_k}(s_x\le H\mid\hbox{outside these six links})
\le6(9216 D u)^5\le2^{-700}(u/d)^5 .                              \tag{2}
$$

Whenever two sites differ by at least three in one local box coordinate, their actual unit-cube words have disjoint links. Conditional estimates for their necessary tests multiply by the tower property. This requires no independence of the histories.

**Box count.** Partition the fine periods into lengths between $L$ and $2L$ and drop intermediate-box edges from $H_0=\operatorname{Re}D_W(0)$. The [Neumann argument](sign.md) at energy $u$ still bounds the variance of the norm of a normalized box spinor by $2L^2u\le1/2048$. At most $v/128$ sites of a box of volume $v$ have norm below $1/(2\sqrt v)$. Use sites one layer inside both ends of every interval. They comprise at least $(1-2/L)^4>7/8$ of the box since $L\ge128$. A fixed elementary plaquette may now be counted from four corners. Each edge belongs to at most six plaquettes and the squared four-hop telescope costs four, hence

$$
\sum_{x\ {\rm interior}}s_x^2\|\psi_x\|^2
\le 96\sum_{\ell\ {\rm internal}}\|\nabla_\ell\psi\|^2\le192u.
$$

At most $3v/16$ sites above the spinor norm threshold can have $s_x>H$. At least $v/2$ sites are bad. Splitting by their four coordinates modulo three gives at least $v/162$ bad sites in one of 81 classes with disjoint tested words. Union over all subsets and classes in (2) bounds the probability of a low box mode by

$$
81\cdot2^v\,[2^{-700}(u/d)^5]^{v/162}
\le 2^{-2v}(u/d)^{5v/162}.
$$

The interior is lifted across any periodic seam, with the thermal sign kept in the differences. Disjointness of the selected edge sets also holds on a period quotient because these tests use only internal edges of the box. Min–max and addition of the box dimensions consequently give

$$
\frac1{12V_0}\mathbb E_{F_k}\operatorname{Tr}1_{[0,u]}(H_0)
\le 2^{-2L^4}(u/d)^{5L^4/162}.                                     \tag{3}
$$

At $u=d$ a union over boxes gives the exceptional probability $e$ for a global mode below or equal to $d$, under **each** source weight. On its complement the real part of either precision is at least $hI$; the repeated pin is nonnegative. Continuation to positive mass fixes the positive orientation. The absolute complementary minors there are at most $|P_m|h^{-k}$ on unit rows for the pertinent fine Pfaffian $P_m$. Normalizing first in their own $F_k$ laws proves (1) exactly as in the unlifted signed proof. Their nonzero normalizations follow, if needed, from the explicit uniform fine field in the cap interpolation proof; for the unpinned case the same field works.

For $m\ge0$, (3) also bounds the singular-value count of the appropriate fine precision. With $b=5L^4/162$ the normalized inverse moment of order $0<p<b$ is at most $d^{-p}[1+2^{-2L^4}b/(b-p)]$, by integration of the count. This bound has no depth factor and requires no averaging of the last gauge field. The pin can be nonlocal on the finest lattice; no nearest-neighbor propagation estimate for its inverse follows here.

On $g_N^2=K/\log N$ at fixed physical volume, $d^{-1}\le C_K(1+\log N)^2$ and $L^4\ge c_K(\log N)^4$ eventually. Thus (1) applies uniformly at fixed $V$ even for $-(1-\eta)d\le m<0$, $0<\eta<1$. Each physical original row of resolution $R$ costs its exact norm $\sqrt a/R^2$. With the terminal spinor retained, the normalized repeated kernel supplies the same $c_j C^{-1}$ contact, and in its density the linear terminal insertion into the fine Gaussian has row norm at most $3^{-j/2}/c_j$ per unit terminal coordinate. Its explicit exterior quadratic is kept with coefficient $c_j^{-1}$ before evaluating the remaining original and mixed rows by (1). This controls conditional fixed-degree mixing, including contacts and saturation. The certified negative width here is of order $g^4$; the signed physical estimates at the negative first-step mass of order $g^2$ remain open.
