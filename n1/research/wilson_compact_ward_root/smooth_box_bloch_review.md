# Independent review of the flat Bloch pressure at the fixed negative mass

OpenAI Codex, independent internal mathematical reviewer, 4 December 2026, Wilson–Majorana B08/C14, input `63c9bb5fb938efe24113a77712321af9530d0b98`. Retain $a=1/2592$, $m=-a$, $V=N^4$, $\beta=4\log N$ and the [smooth matrices and positive sampling weights](smooth_box_pressure.md). This calculation concerns the original signed vacuum normalization and the comparator pressure.

**A common gauge frame.** For each field the translated tree-frame proof bounds the sum of all framed adjoint-link chords by $CV(l^{-1}+l\sqrt{E/V})$. In detail the $CV/l$ coarse boundary bonds have chord at most two and the remaining chords cost at most $Cl$ times the sum of all fundamental plaquette chords in one of the translated frames. This is a sum of nonnegative terms before one forms any matrix. Taking only the fine bonds internal to the prescribed $50/51$ Neumann boxes gives the identical bound. Hence the same frame compares both $D$ and $W_{\rm box}$ to their flat matrices in trace norm with that upper bound, uniformly for arbitrary relative positions of the two partitions. The thermal seam multiplies the same hop by the same scalar in both frames. [Original gauge-frame proof, equation (1)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7edf83203d21f2ba98f3566d86c5d56dca80c5e4/n1/research/openai_november_reproduction_20261201/majorana_elimination/endpoint_pfaffian_pressure.md)

At fixed $a$, Fourier inversion for the smooth cutoff uses
$$
 \|e^{iuA}-e^{iuB}\|_1\le |u|\,\|A-B\|_1
$$
for Hermitian $A,B$, by Duhamel and unitary invariance of trace norm. Thus the same trace-norm comparison with a fixed multiplicative constant holds for $S$ and $S^2$. It holds for $M=D+S^2$, its inverse by the resolvent identity and $\|M^{-1}\|\le1/a$, and finally for $R=I-SM^{-1}S$. The half trace of the log singular values of $M$ has Lipschitz constant $1/(2a)$ in trace norm by the singular floor and Mirsky's inequality. The clipped log singular traces of $R,D$ have constants $1/(2\eta)$ and $1/(2a)$ for residual threshold $\eta>0$ and physical threshold $a$.

Let $G=\log[p_M H_\eta(R)/H_a(D)]$, with $p_M$ the charge-normalized fast Pfaffian and $H$ clipping once per singular pair. In each of the two positive laws for this ratio, $\mathbb E E/V\le C_\eta/\beta$. Their weights have pointwise upper bounds $e^{C_\eta V}$, and their partitions dominate the signed $Z_m\ge(1-a)^{6V}Z_{\rm g}(\beta)$. Jensen applied to $e^{\beta E/2}$ and the pure partition ratio proves the energy estimate. Take $l=\lfloor\beta^{1/4}\rfloor$ in the common-frame bound. Under either law, $\mathbb E|G-G(I)|/V\le C_{a,\eta}\beta^{-1/4}$, where $I$ is the flat field on this very torus. Jensen in the two laws brackets $\log(Z_\eta/Z_{H_a})$ between their expectations of $G$. The [physical clipping theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7edf83203d21f2ba98f3566d86c5d56dca80c5e4/n1/research/openai_november_reproduction_20261201/majorana_elimination/physical_clipping_pressure.md) adds at most $C(\beta^{-1/5}+N^{-1})$ per site from $Z_{H_a}/Z_m$, since the flat singular floor is $a$.

**All admitted torus sizes.** Delete one interior coordinate value in each interval of length $51$, on each axis separately. There are at most $49$ deletions per axis. On the remaining ordered coordinates the side is $N'=50\lfloor N/50\rfloor$ and every interval contains $50$ sites. Keep the temporal seam at the same original partition boundary. Compare the flat operators on this embedded torus by extending $D$ by the identity and the lift by zero on all removed sites. At most $4\cdot49N^3$ sites were removed. Only their neighboring layers and the deleted sites occur in the difference of the Wilson hops. The box lifts agree exactly on all original boxes avoiding a deleted plane; the remaining boxes lie in at most $4\cdot49$ strips of width at most $51$. Thus the two differences have bounded operator norm and rank at most $C_aN^3$. The extended fast matrices remain accretive, and the extended residual is the identity on the deleted sites. The same trace-norm inequalities therefore cost at most $C_{a,\eta}N^3$ in $G(I)$. For $0<\eta\le1$ the deleted identity sites contribute zero. This comparison permits all placements of the long intervals.

**Bloch normalization.** Use $L=50$ for the cell side and $k$ for its four dimensionless quasi-momenta on $[-\pi,\pi)^4$. At flat links $S=\sqrt{2a}P$ with $P$ the projection onto the constant color and spin rows of each cell. At each $k$ the fiber of $P$ has dimension $12$. The folded Wilson momenta are $p=(k+2\pi n)/L$ with $n$ running over the $L^4$ alias classes. The nonnegative weights of the constant cell vector on these momenta are
$$
 w_n(k)=\prod_{\substack{\mu\in\{1,2,3,4\}\\\mathrm{coordinate\ axes}}}
 \left|L^{-1}\sum_{\substack{0\le j<L\\\mathrm{cell\ positions}}}
          e^{ip_\mu j}\right|^2 ,\qquad
 \sum_{\substack{n\\\mathrm{alias\ classes}}} w_n(k)=1 .
$$
The last equality is the discrete Parseval identity. The compression of the physical inverse to the constant vector is $B(k)=\sum_{n\;\mathrm{alias\ classes}}w_n(k)D_{-a}(p)^{-1}$. Its spin symbol is a real scalar plus $i$ times a real linear combination of Euclidean Clifford matrices. Consequently $I+2aB(k)$ has a single singular magnitude $\rho(k)=\|I+2aB(k)\|$, repeated twelve times including color. This is exactly $R^{-1}$ on the active fiber; all other residual singular values are one. As $D_{-a}$ has a gap $a$, the finite folded sums are smooth with bounded first derivatives, with indices permuted across each momentum seam. In particular $\rho(k)\ge1$ by contraction and it is Lipschitz.

At flat links $H_a(D)=|p_D|$, so $G(I)$ is exactly the sum of the logarithms of the clip factors relative to the residual singular values. For $0<\eta\le1$ the limiting excess per site is therefore
$$
 \lim_{\substack{N\to\infty\\3\mid N}}\frac{1}{V}\log\frac{Z_\eta}{Z_m}
 =
 \frac{6}{50^4}\int_{[-\pi,\pi]^4}
     \log_+(\eta\rho(k))\,\frac{d^4k}{(2\pi)^4} .
$$
Here $\log_+(s)=\max(0,\log s)$ and the factor $6$ counts the six paired physical entries of a constant cell vector. The Lipschitz integrand gives error at most $C_{a,\eta}/N'$ on the coarse grid with the physical temporal half-shift. Also $|(N'/N)^4-1|\le196/N$. Together with the two-law comparison this bounds the total error per site by $C_{a,\eta}(\beta^{-1/5}+N^{-1})$. For $\eta>1$ one must also include $(6-6/50^4)\log\eta$ for the inactive entries; in the full measure $Z_\eta=\eta^{6V}Z_M$ for all $\eta\ge1$.

**Strict threshold bounds.** Continuity on the compact momentum torus gives zero limiting pressure exactly for $\eta\le(\max_k\rho(k))^{-1}$. For a folded momentum $p$, put $y_\mu=1-\cos p_\mu$ and $w=\sum_{\mu\;\mathrm{axes}}y_\mu$. With $\sigma_{-a}(p)$ the flat Wilson singular magnitude,
$$
 2\sigma_{-a}(p)^2-(2-a)^2 w
 =4\sum_{\substack{\mu<\nu\\\mathrm{axis\ pairs}}}y_\mu y_\nu+a^2(2-w).
$$
For $w\le2$ this is nonnegative. For $w>2$, $\sum_{\mu\;\mathrm{axes}}y_\mu^2\le2w$ bounds it below by $(2w-a^2)(w-2)>0$. Consequently
$\|I+2aD_{-a}(p)^{-1}\|=\sigma_{+a}(p)/\sigma_{-a}(p)\le(2+a)/(2-a)$, with equality only at momenta having one coordinate $\pi$ and three zero coordinates. Since $50$ is even, these fold to $k=0$, where the weights select only $p=0$ and $\rho(0)=1$. For all other $k$ every term in the finite convex combination has strictly smaller norm. Compactness gives $\max_k\rho(k)<(2+a)/(2-a)$.

At $k=(\pi,0,0,0)$ only a single axis is active. Let $w=1-a$ in this last computation. On its two gamma eigenspaces the physical matrix is $wI-T$ or its transpose, where the real shift obeys $T^{50}=-I$. On the unit constant vector, the quadratic form of $T^j$ is $(50-2j)/50$ for $0\le j\le49$. Therefore the compression of $(wI-T)^{-1}$ is the positive rational scalar
$$
 B(\pi,0,0,0)=
 \frac{\displaystyle\sum_{\substack{0\le j<50\\\mathrm{shift\ powers}}}
                   (50-2j)w^{49-j}/50}{1+w^{50}} .
$$
Exact fraction arithmetic gives $419/1000<B(\pi,0,0,0)<21/50$, hence the threshold is at most $[1+2aB(\pi,0,0,0)]^{-1}<1$. Together with the strict lower bound this proves a nonempty interval of zero-cost clips above $(2-a)/(2+a)$ and a nonempty interval of positive-cost clips below $1$. The critical momentum of the full four-variable maximum and the sign of the Ward numerator have separate determination problems.

On a full one-axis line write $z=e^{ik_1}$ with the other three momenta zero. Now $T^{50}=zI$ and the constant-vector expectation of $T^j$ is $1-j/50+(j/50)z$. In one spin eigenspace its compressed inverse has the form $(A_0+A_1z)/(w^{50}-z)$ for real $A_0,A_1$, by the same finite resolvent polynomial; the other compression is its complex conjugate. Consequently $\rho(k_1,0,0,0)^2$ is a quotient of two affine functions of $\cos k_1$ with a strictly positive denominator. Its derivative with respect to $\cos k_1$ has constant sign. The values at $k_1=0,\pi$ are respectively one and strictly greater than one. This proves the exact maximum on each one-axis line occurs at its antiperiodic endpoint.

The lower threshold margin can also be made explicit. For $h=(2+a)/(2-a)$, take the central alias $p=k/50$ in the centered zone. Its $w=\sum_{\mu\;\mathrm{axes}}(1-\cos p_\mu)$ is less than $1/64$ and $\sigma_{-a}(p)^2\le a^2+2w+w^2<1/16$. The square difference formula above gives
$$
 h^2-\frac{\sigma_{+a}(p)^2}{\sigma_{-a}(p)^2}
 =\frac{4a[2\sigma_{-a}(p)^2-(2-a)^2w]}{(2-a)^2\sigma_{-a}(p)^2}>16a^3 .
$$
Since $h<2$, this alias has norm below $h-4a^3$. Its weight is at least $(4/\pi^2)^4>1/256$, using $|\sin(k_\mu/2)|\ge|k_\mu|/\pi$ and $50|\sin(k_\mu/100)|\le|k_\mu|/2$ (use the limit at zero). It follows that $\rho(k)\le h-a^3/64$ uniformly.
