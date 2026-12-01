# Screening every exterior Gauss sector on a finite Wilson box

Independent proof check by OpenAI Codex. Take the signed-mass compact Wilson transfer $T=K^{1/2} B K^{1/2}$ with spatial period $N\ge8$, temporal period $M\ge3$, $\beta\ge4$ and $|m|\le1/2592$. Here $K$ is the product kinetic convolution and $B$ is the spatial gauge times canonical Fock density. The joint electric labels on all bonds have the probability given by their commuting spectral projections in $T^M/\operatorname{Tr}_{\rm phys}T^M$. For the doubled spin $l$ on one specified bond, put $u_l=\log[\lambda_0(\beta)/\lambda_l(\beta)]$, where $\lambda_l=2e^{-\beta}I_{l+1}(\beta)/\beta$. There exist numerical $A,c,C>0$ such that
$$
 \Pr(l\ge L)\le C e^{-c u_L}\qquad (L\ge A\beta).
$$

**Bessel weights.** By the Bessel recurrence and decreasing order dependence of $I_n(\beta)$,
$$
 \frac{2(n+1)}{\beta}
 \le\frac{I_n}{I_{n+1}}
 =\frac{2(n+1)}{\beta}+\frac{I_{n+2}}{I_{n+1}}
 \le 1+\frac{2(n+1)}{\beta}.
$$
The costs $u_l$ are nonnegative, increasing sums of $\log(I_n/I_{n+1})$ from $n=1$ to $l$. For $l\ge4\beta$ the last at least $l/2$ summands yield $u_l\ge(l/2)\log(l/\beta)$. The upper bound is $u_l\le l\log(1+2(l+1)/\beta)$. For fixed nonnegative integers $D,b$ and fixed $s>0$ these imply
$$
 u_{Dk+b}\le C_{D,b}(\beta+u_k),\quad
 \log(1+k)\le s u_k+C_s\beta,\quad
 \sum_{k\ge0} e^{-s u_k}\le C_s\beta .
$$
For the first estimate split at $k=4\beta$; above the split use the lower bound at $k$ and the upper bound at $Dk+b$. For the second, $\log(1+k)/k\to0$ while $u_k/k\ge\log(4)/2$ above the split. The last estimate uses a geometric tail there.

**Joint projection and exterior charges.** For a box with internal bond set $I$, detach those bonds by deleting their incident spatial plaquette factors and setting their spatial fermion hoppings to zero on every slice. Denote the resulting transfer by $T_0$. The [single-bond comparison](tube_review.md) iterates: the reduced spatial shifts along a lattice direction are still contractions at every intermediate bond strength, each changed bond costs at most four spatial plaquettes and a fixed relative Fock derivative. Thus $e^{-C\beta |I|}T_0\le T\le e^{C\beta |I|}T_0$. This bound holds before projection and under compression. Let $P$ be the simultaneous projector onto specified internal labels $(l_e)_{e\in I}$ and write $Z=\operatorname{Tr}_{\rm phys}T^M$. Schatten Hölder on the marked kinetic step gives
$$
 \Pr(P)^M\le \operatorname{Tr}_{\rm phys}[(PTP)^M]/Z .
$$
Indeed the marked step is $B^{1/2}K^{1/2}P K^{1/2}B^{1/2}$. It has the same nonzero eigenvalues as $PTP$. The comparison of both numerator and denominator to $T_0$ by eigenvalue min–max therefore costs $e^{2C\beta |I|}$ after the $M$th root.

In $T_0$ all internal links occur only through their kinetic convolution. Impose the exterior site Gauss constraints first and split the remaining exterior Hilbert space under the product of gauge groups at the box vertices. For its spin tuple $q=(q_v)$, let $z_q\ge0$ be the thermal trace on the exterior multiplicity space. On its representation factor the exterior transfer is the identity times that multiplicity-space operator. Thus its contribution to the numerator at fixed internal labels is
$$
 z_q\,m(q,l)\prod_{e\in I}\lambda_{l_e}^M,\qquad
 m(q,l)=\prod_v\dim\operatorname{Hom}_{SU(2)}
   \left(V_{q_v},\bigotimes_{e\in I:\,e\ni v}V_{l_e/2}\right)
 \le\prod_{e\in I}(1+l_e)^2 .
$$
Here $V_j$ is spin $j$, whose dual is equivalent to $V_j$. The constrained denominator sums this same positive expression over all internal labels for each $q$. In the proof below the replacement of the labels may depend on $q$. Comparing within its own denominator summand and summing the resulting inequalities over $q$ produces no factor counting charge sectors. One never assigns a pointwise sign to a four-dimensional Pfaffian.

**Inside spins with the same exterior charges.** Use coordinate boxes of side $2r$ nested about the selected bond so that one fresh layer is added on both sides along each direction. For example, for the bond between $0$ and the first basis site use coordinate intervals $[1-r,r]$. The internal bonds have both ends in the box; the full torus additionally contains all seam bonds. A boundary site has an incident bond to the complement. At an interior site the only exterior representation is its six-mode Fock space $\Lambda(V_1\oplus V_1)$, so $q_v\le2$. At a boundary vertex with $m(q,l)>0$, $2q_v\le\sum_{e\in I:\,e\ni v}l_e$. Also $2q_v+\sum_{e\in I:\,e\ni v}l_e$ is even at every vertex.

Tile each plane of each proper box by disjoint four-vertex squares of side one. Put $l'_e=l_e\bmod 2$ off their boundaries. For each square choose the least even integer $H\ge2+\max_{v\ \rm on\ square}q_v$ and assign $l'_e=H+(l_e\bmod2)$ on its four sides. At each vertex the doubled spins to be coupled to the singlet are $2q_v$ and the incident $l'_e$. Their sum is even. The two large edge labels differ by at most one, and their sum is at least $2q_v$. Off-square labels are zero or one. If one large label exceeds the sum of all the other entries, it must exceed the opposite large entry by exactly one with every additional entry zero, contrary to evenness. Thus every polygon inequality holds. The $SU(2)$ coupling rule gives a singlet precisely for integer labels with even sum and largest entry at most the sum of the rest. This follows by successive tensor products, whose doubled-spin labels run by twos from $|a-b|$ through $a+b$. Hence $m(q,l')\ge1$.

Write $S_r$ for the sum of $u_{l_e}$ over internal edges incident to a boundary vertex and $E_r$ for the sum over all internal edges. On each square, $H+1\le 7+3k$, where $k$ is the largest old label on the bounded set of internal edges incident to boundary vertices of that square, or zero if this set is empty. Each such edge is counted at most twice over squares. By the Bessel estimates the replacement obeys
$$
 \sum_{e\in I}u_{l'_e}\le C\beta r^3+C S_r .
$$
At the final, whole-torus box, every vertex is interior including at odd spatial period. Take the disjoint coordinate lines in one direction as a covering by cycles, choose the fixed even $H=4$, and again preserve individual parities. The same polygon proof works and the cost is at most $C\beta N^3$, with $S_r=0$. For odd $N$ the last proper box has side $N-1$; use $r=\lceil N/2\rceil$ for the final torus. For even $N$ the last proper box has side $N-2$.

Comparing the product kinetic weights with this one positive denominator term in each exterior sector gives their ratio at most $\exp[M(-E_r+C\beta r^3+C S_r)]$. The old multiplicity contributes at most $\exp[\varepsilon E_r+C_\varepsilon\beta r^3]$ after the time root for any fixed $\varepsilon>0$, from the dimension bound and the second Bessel estimate. Together with the transfer comparison,
$$
 \Pr((l_e)_{e\in I})\le
 \exp[C_\varepsilon\beta r^3-(1-\varepsilon)E_r+C S_r].
$$

**First boundary of small cost.** Fix $\varepsilon=1/8$ in the last display. Choose $0<\eta<1$ so that $C\eta\le1/8$ and put $\alpha=(1-\eta)^{-1}>1$. Every internal edge touching a boundary vertex of a proper box lies outside the preceding smaller box. Hence $S_r\le E_r-E_{r-1}$, taking $E_0=0$. For a configuration with central label $l\ge L$, let $r$ be the first radius with $S_r\le\eta E_r$. Such a radius exists because the final boundary is empty. At earlier radii $s\ge2$ one has $E_s\ge\alpha E_{s-1}$, and $E_1\ge u_L$. Consequently
$$
 E_r\ge u_L\,\alpha^{\max(0,r-2)} .
$$
For fixed $r$, sum the probability bound for all joint configurations witnessing this first radius. Drop the restrictions once their two bounds on $S_r$ and $E_r$ have been used. Reserve $E_r/4$ for summing the internal labels. The total per radius is at most
$$
 \exp[C'\beta r^3-\tfrac12 u_L\alpha^{\max(0,r-2)}],
$$
since $|I|\le C r^3$ and $\sum_{k\ge0}e^{-u_k/4}\le C\beta$. Choose $A>4$ so large that $u_L\ge (A\log A)\beta/2$ absorbs $4C'\beta\sup_{r\ge1} r^3\alpha^{-\max(0,r-2)}$ when $L\ge A\beta$. The remaining series over $r$ is bounded by $C e^{-c u_L}$ uniformly in $N,M$. This proves the claim.

Combining the tail with the [one-bond entropy estimate](README.md) gives $\mathbb E[l(l+2)]\le C\beta$: below $A\beta$, $l^2\le C_A\beta l\log(1+l/\beta)$, while above it the obtained tail decays exponentially in $l$. This supplies the electric moment used by the separated physical current and the contact inequality at either mass sign.

**Arbitrary nonempty finite seed of bonds.** The same proof gives, for a spatial bond set $S$ of any shape,
$$
 \Pr\!\left(\sum_{e\in S}u_{l_e}\ge h\right)\le C e^{-c h}
 \qquad(h\ge A\beta |S|).
$$
Partition each periodic coordinate into consecutive intervals of length two or three (for odd $N$, use one triple). Their Cartesian products tile the spatial torus. Start from every tile meeting an endpoint of $S$, at most $2|S|$ tiles. At radius $r\ge0$ include every tile at tile-graph distance at most $r$ from these seeds and take all bonds whose endpoints belong to the resulting vertex set. Every seed bond is present at radius zero. There are at most $2|S|(2r+1)^3$ tiles and $C|S|(1+r)^3$ internal bonds. After one further tile step every vertex of the previous set is interior: a nearest-neighbor lattice bond can stay within its tile or enter a tile sharing a face. This gives $S_r\le E_r-E_{r-1}$ for $r\ge1$, and the last boundary is empty.

In each included tile choose the least even $H\ge 2+\max q_v$. On every intra-tile bond use $H+(l_e\bmod2)$ and on every other internal bond use $l_e\bmod2$. Every vertex has at least three intra-tile edges; $2q_v\le2H$, and the other two large entries already dominate any large entry $H+1$. Hence all polygon inequalities hold and parity is preserved. Each tile contains at most 27 sites and 81 internal bonds. Each old boundary edge is charged to at most two tiles. Therefore the kinetic replacement costs at most $C\beta |S|(1+r)^3+C S_r$, also at the final radius. The first good radius satisfies $E_r\ge h\alpha^{\max(0,r-1)}$ because $E_0\ge h$. The corresponding sum over label assignments and radii costs at most
$$
 \sum_{r\ge0}\exp\!\left(C\beta |S|(1+r)^3
              -\tfrac12 h\alpha^{\max(0,r-1)}\right)
 \le C'e^{-c h}
$$
when $h\ge A\beta |S|$, with the same geometric absorption as above. This construction works for disconnected sets, wrapping sets, and both parities of $N$.

**Static integer-spin partitions.** On $p\ge1$ specified sites attach at most one static spin $s_v\in\{0,1,\ldots,J\}$ per site, and denote the resulting ordinary Gauss-invariant physical partition by $Z_{\rm stat}$. The bonds and local Wilson couplings are unmodified. Then
$$
 e^{-C_J\beta p M}\le Z_{\rm stat}/Z\le e^{C_J\beta p M}.
$$
First the arbitrary-seed bound and its proof apply in the static sector as well: absorb the static factors into the exterior when decomposing the detached transfer. The largest interior exterior spin is now $2+J$, while a boundary exterior spin on an allowed tuple is still bounded by the sum of its incident internal spins. Parity of the required combined exterior spin equals the old internal parity. The tiling proof and time replication are unchanged, with constants depending only on $J$.

Take all tiles containing the specified sites and all their face-neighbor tiles. Their union has at most $7p$ tiles. Its internal edge set $I$ has cardinality at most $C p$, and each charged vertex is interior. In either full physical sector the projector $P$ onto internal energy $E_I=\sum_{e\in I}u_{l_e}\le A_J\beta p$ has expectation at least $1/2$ by increasing $A_J$. This is a single orthogonal projector commuting with the product kinetic operator. The marked-step Hölder proof therefore yields $Z_{\rm source}\le 2^M\operatorname{Tr}_{\rm source}[(PTP)^M]$ for either choice of source, static or uncharged. The detached comparison has the same volume cost in both spaces.

For the comparison between sectors decompose the exterior *without* static factors. Its same multiplicity-space trace $z_q$ occurs in both partitions, since all charged vertices are interior to $I$ and the static transfer is the identity. At a charged vertex $q_v\le2$; elsewhere a contributing source tuple obeys the ordinary boundary charge bound above. For each $q$ and legal source assignment in $P$ preserve every link parity and choose each tile's even $H\ge2+\max_{v\text{ in tile}}(q_v+J)$ minimally. In the target sector the singlet criterion now includes both $2q_v$ and $2s_v^{\rm target}$. Evenness holds because the static spins are integral in both sectors. The three same-tile edge labels at every vertex dominate any one large edge or either exterior or static entry. Thus the target multiplicity is at least one. Its assignment has $E'_I\le C_J\beta |I|+C E_I\le C'_J\beta p$. The source multiplicity is at most $(2J+1)^p\prod_{e\in I}(1+l_e)^2\le e^{C_J\beta p}$ on $P$. The number of assignments there is at most $e^{A_J\beta p/4}(\sum_{k\ge0}e^{-u_k/4})^{|I|}\le e^{C_J\beta p}$. All these estimates are uniform in $q$.

For fixed $q$, divide by the common $z_q\lambda_0^{M|I|}$ (discard zero summands). The source low-energy detached trace is bounded by $e^{C_J\beta p}$, while the target full detached trace is at least $e^{-C_J\beta p M}$ whenever that source trace is nonzero. Summing the sector inequalities, undoing the two detachment comparisons and absorbing $2^M$ proves $Z_{\rm source}\le e^{C_J\beta p M}Z_{\rm target}$. Interchanging the roles gives the other bound. The argument has no dependence on distances between the sites.

**Schatten bound for a marked kinetic step.** Let $R$ project onto $\sum_{e\in S}u_{l_e}\ge h$. For period $M\ge3$ write $\|\cdot\|_M$ for the Schatten norm and $\|T\|_M=Z(M)^{1/M}$. The detached, charge-resolved ratio was established for every fixed assignment projector $P$ *before* applying the single-time probability inequality. It bounds
$$
 \frac{\|T^{1/2}P T^{1/2}\|_M}{\|T\|_M}
 =\left(\frac{\operatorname{Tr}[(PTP)^M]}{Z(M)}\right)^{1/M}
 \le \exp[C_\varepsilon\beta |S|(1+r)^3-(1-\varepsilon)E_r+C S_r].
$$
Sum over the first-good-radius assignment cover of $R$. The underlying projections commute, so $R$ is bounded above by their sum as a quadratic form. For a countable family take finite unions increasing to the cover, apply positive-operator Schatten monotonicity and the triangle inequality to each finite union after congruence by $T^{1/2}$, then use monotone continuity of the trace norms. The previous label and radius summation gives uniformly in $M$,
$$
 \frac{\|T^{1/2}R T^{1/2}\|_M}{\|T\|_M}
 =\frac{\|R T^{1/2}\|_{2M}^{2}}{\|T\|_M}
 \le C e^{-ch},\qquad
 \frac{\|R T\|_M}{\|T\|_M}\le C^{1/2} e^{-ch/2}.
$$
The second inequality multiplies the two half-powers with Hölder. Letting $M\to\infty$ gives the same statements in operator norm at every fixed spatial lattice. For the projector $P_L$ onto $l\le L$ on every spatial bond, $1-P_L$ is bounded by the sum of the $3N^3$ one-bond high projectors. Thus, for $L\ge A\beta$,
$$
 \frac{\|T-P_L T P_L\|_M}{\|T\|_M}
 \le 2(C N^3 e^{-cu_L})^{1/2},\qquad 3\le M\le\infty .
$$
Here $M=\infty$ denotes the operator norm. At $\beta=4\log N/K_0$, $K_0>0$, any prescribed $N^{-D}$ bound follows by taking $L=\lceil A_D\beta\rceil$, with $A_D$ depending on $D,K_0$.

For a physical current mark, the contracted single-bond generator $J$ commutes with all the electric projections, with $\|J P_l\|\le C l$ for its own single-bond projector $P_l$. For $JT/\sqrt\beta$, the contribution of labels $l>L$ in Schatten $M$ norm is at most
$$
 \frac{C\|T\|_M}{\sqrt\beta}
 \sum_{l>L} l e^{-cu_l/2}.
$$
This follows by using $P_l\le\mathbf1_{\mathrm{label}\ge l}$ and the half-power bound before Hölder. The retained generator commutes with $P_L$ and has norm at most $CL$, so its compression error is at most $(CL/\sqrt\beta)\|T-P_LTP_L\|_M$. Sum the two source bonds and take adjoints for the other coherent row. The centered original magnetic and force terms $T^{1/2}YT^{1/2}$ have $\|Y\|\le C\sqrt\beta$ in canonical normalization, so their two-sided compression error is bounded by $2\|Y\|\|(1-P_L)T^{1/2}\|_{2M}\|T^{1/2}\|_{2M}$. The estimates concern the literal compressions of the original physical marked steps. For $M=N$ and fixed source order, telescope the ordered product of its $M$ full steps, applying Hölder with exponent $M$ at each step. The number of replacements, the factors from the fixed number of marks, and the normalized denominator error are all polynomial in $N$ times the exponential cut error. The same proof works when $M$ grows at most polynomially in $N$. Since $u_l\ge(l/2)\log(l/\beta)$ above the cutoff, increasing $A_D$ therefore gives absolute normalized trace error $\le C_D N^{-D}$ also for microscopic nonoverlapping source separations. The scalar *joint* contact of the original derivation is covered separately by its color-summed double-commutator identity in [§6](README.md), which adds only fixed polynomial label and coupling factors.

For the physical Hamiltonian $H=-N\log(T/\|T\|)$ and the similarly normalized $H_L$ on the retained range, take $D>4$ and write $\delta\le C_D N^{-D}$ for the operator-norm distance of the two ground-normalized transfers, with the compressed one extended by zero. Replacing its norm normalization costs at most another copy of the original norm error. For positive contractions at distance $\delta$, their $s$-powers have norm distance $\le\delta^s$ for $0<s<1$, by operator monotonicity and the scalar inequality $(x+\delta)^s\le x^s+\delta^s$. For $s\ge1$ telescope $\lceil s\rceil$ copies of the $s/\lceil s\rceil$-power to bound the distance by $(1+s)\sqrt\delta$. Integrating at $s=Nt$ with weight $e^{-t}dt$ proves
$$
 \|(1+H)^{-1}-P_L(1+H_L)^{-1}P_L\|
 \le\frac{1}{N|\log\delta|}+(1+N)\sqrt\delta
 \le \frac{C_D}{N\log N}.
$$
All operators in this comparison belong to the same spatial regulator.
