# Periodic roots and reflection of a two-mark experiment

[Source names and line ranges](SOURCES.tsv) refer to the public pin in the README. **Trajectory** gives $a_s=1/(n_0 L^s)$ and $p=d/a_s$ sites per axis. **AP hierarchy** retains this geometry with minus signs on all four spin seams and a target selected for that spin. Only absolute costs enter the spatial argument. The sign in an ordered product and the signed half-reflections must already belong to the physical experiment.

## 1. From an anchored cost to the full spatial sum

Set $m=a_s^{-1}$. Enlarge the fixed physical box to $[-B,B]^4$ and choose integer upper bounds for $B,C$ once. At a root $o$ and cover $n$, let $c(o,n)$ be the nonnegative sum of the grouped costs in **Connected** (1) with radii included and the cover exponential removed. In the notation of **Scalar** (4) let $f(o,n)$ dominate the absolute evaluated contributions, including their physical radii. The input to a *Layer* consists of the following bounds for all roots and all finite $K$.

$$
 \sum_{n<K} e^{2n} c(o,n)\le E,\qquad
 0\le f(o,n)\le A(1+n)^4 c(o,n).
$$

For every nonzero $f$, require that in each coordinate $x$ there exist $k\in\mathbb Z$ and $|y|\le B$ with
$$
 \left|(x+kp)/m-y\right|\le C(1+n).
$$
Here $x$ is the canonical integer representative. This follows in the intended application from the recorded anchor and descendants, the fixed physical support and the bound on $b_s a_s$ in **Tests** (1). Only the evaluated rows must vanish off that support. The rooted budget remains meaningful even when its cost is nonzero at every site.

The lifted integer has absolute value at most $r=(B+C)m(1+n)$. Its residue is exactly $x$. The image of the integer interval has at most $2r+1$ elements even if the interval winds several times. The product has at most
$$
 [2(B+C)+1]^4 m^4(1+n)^4
$$
elements. This estimate uses neither uniqueness of a lift nor transport of a reading between roots.

Use $K=n+1$ to get $c(o,n)\le E e^{-2n}$. The Taylor loss costs four powers in addition to the four for the roots. From $1+n\le8 e^{n/8}$ one gets $(1+n)^8 e^{-2n}\le8^8 e^{-n}$. Write
$$
 H=[2(B+C)+1]^4 8^8/(1-e^{-1}).
$$
The shell estimate and geometric summation give
$$
 \sum_{n\ge h}\sum_o f(o,n) \le Hm^4 A E e^{-h}\quad(h\in\mathbb N).
$$
The proof also establishes summability before reordering the finite root sum and the series. For Banach-valued rows dominated by $f$, norm summability gives the same estimate at $h=0$ for the collected value. No infinite sum is assigned a value by default on a divergent series.

For the subtracted scalar in **Scalar** (2)–(5), insert $m=n_0L^s$, $E=W L^{-s/25}$ and $A=T(L^{-9s/10})^4 L^{-4s/5}$. Here $W$ includes the squared radius and $T$ includes the Taylor and label factors. In degree two the degree factor $(1+k)^4 2^{-k}$ is $81/4$. For the general estimate the bounded degree factor is part of the evaluation hypothesis. The resulting exponent is $4-36/10-4/5-1/25=-11/25$. Summing over $t\le s<N$ gives
$$
 Hn_0^4 T W\,\frac{L^{-11t/25}}{1-L^{-11/25}} .
$$
This concerns the evaluated remainder after the prescribed subtraction in the exponent. The unsubtracted scalar need not satisfy the estimate.

## 2. A separated pair and the actual depth sequence

Suppose the two arguments reach one root in a separating coordinate within $C(1+n)/R$, using possibly different windings, and their coordinate gap is at least $\delta>0$ modulo **every** period. For a pair in the fixed box, an ordinary coordinate gap suffices once $d\ge2B+\delta$, by the reverse triangle inequality. The separating coordinate may depend on the entry. Subtract the two displacements and use the gap at the difference of the windings. This yields
$$
 n\ge \delta R/(2C)-1.
$$
Thus the preceding tail with the nonnegative integer ceiling gains $e\exp(-\delta R/(2C))$. The factor $e$ covers small scales as well. Taking $R=\mu^s$ with $\mu>1$, $A=1$, and $E=\varepsilon G^s$, gives for arbitrary finite sets of scales
$$
 \sum_s \left|\mathrm{scalar}_s\right|\le K\varepsilon,\qquad
 K=H n_0^4 e\sum_{s\ge0}(L^4G)^s\exp[-\delta\mu^s/(2C)].
$$
For $q=L^4G,\ a=\delta/(2C)$, the multiplier from one summand to the next is $q\exp[-a(\mu-1)\mu^s]$, eventually at most $1/2$. This also handles $G=0$ without dividing by a term. **Products** (13) and **Super** (17) suggest $\mu=L^{19/20}$. The argument needs an incoming exponent-two budget. In particular an exponent spent in the blocking proof cannot be used again here.

At level zero take three operator rows with budgets $K_c\varepsilon,K_1\varepsilon,K_2$ and the same enlarged box. Write $c=H n_0^4$. For the connected operator plus the ordered product with its actual unit phase, submultiplicativity gives $P\varepsilon$, where $P=cK_c+(cK_1)(cK_2)$. All three operators act on the same ket. The statement permits configuration-dependent rows and makes no interchange of the two factors.

Use $V=(dn_0)^4$. In common compensated units let $D$ be the integrated unmarked pairing and write the compensated numerator as the integral of the same pairing times the collected scalar plus the operator pairing. For unit bra, ket norm at most $e^{MV}$ almost everywhere under a probability law, and
$$
 |D|\ge \tfrac12 e^{(M-b)V},
$$
the operator integral has modulus at most $P\varepsilon e^{MV}$. Splitting the integrals and cancelling the common compensation and the scalar's vacuum factor yields
$$
 \left|J/Z\right|\le (K+2P e^{bV})\,\varepsilon .
$$
This uses the half in **Selection**, lines 53–62, and the same $M$ in **Small** (1). It does not divide pointwise by a possibly zero scalar pairing. The equality to the particular regulator integrals remains explicit in the hypotheses.

For exponential gain $\rho^N$, $0<\rho<1$, with $bV\ge0$, the sufficient threshold $bV+w\le N(-\log\rho)$ gives $(K+2P)e^{-w}$ whenever the floor and estimates apply. **Target** (2) supplies the floor eventually in the selected index $j$ at each retained period, with actual depth $N_j$. It makes no assertion about skipped depths. For any rate tending to zero, *selected_cutoffs* first proves fixed-period convergence on that sequence. At stage $k$ intersect the finitely many eventual floor and error conditions for $i\le k$, with tolerance $e^{-k}$. If the resulting threshold is $a_k$, the choice $j_k=k+\sum_{i\le k}a_i$ works and is strictly increasing. Any additional period-specific onsets can be imposed by the same *prefix_selection* lemma. This is a selected diagonal, with no exchange of limits.

## 3. Removing the extensive exponent in the replicated experiment

The all-AP construction in **AP radius** §§2–5 compares separately normalized physical and heat readings. On the heat side the half-space inequality applies at finite depth. The two fitted vacua can differ. **Prior chessboard root** starts with an already raised one-cell inequality. Here the input is the inequality at each elementary cut. The proof derives the four-dimensional occupation bound from these cuts, including on even circles with an odd factor.

Take $2m$ tiles per dimension and $M=(2m)^4$ tiles in total. A state $x$ records any array including its transformed words, signs, operators and joint history prescription. Its Boolean mask records the occupied tiles only. Let $n(x)$ count them. Let $u(x)\ge0$ be the heat modulus after coefficient scaling, bounded by $e^{CM}$ everywhere and at most one for an empty mask, with $C\ge0$.

For each cut of a circular list of slabs $a\,c$ into equal halves require accessible states $y,z$ with slab masks cyclically equivalent to $\operatorname{rev}(a)\,a$ and $c\,\operatorname{rev}(c)$, and
$$
 u(x)^2\le u(y)u(z).
$$
These are the physical Cauchy inequalities to be supplied. Rotating the mask here encodes the location of a cut. The statement never rotates $x$ while retaining its value. Counting the occupied sites in both halves gives $2n(x)=n(y)+n(z)$. Hence $W(x)=u(x)e^{-Cn(x)}$ satisfies $2W(x)\le W(y)+W(z)$, including zero readings.

**One axis.** Suppose $W\le1$ on constant words. If its supremum $S$ were greater than one, all states with a full run would have a common upper bound strictly below $S$. Cut just before a run of length $0<k<2m$. The first reflected word has a cyclic run of length $2\min(k,m)>k$. Given an upper bound $A<S$ for longer runs, the subaverage gives $(A+S)/2$ for the current run. Taking the maximum with one and descending to run length one gives a common upper bound strictly below $S$ for the entire family, a contradiction. This works without a maximizing decorated state or a lower bound on nonzero readings.

**Four axes.** A condition satisfied separately by each slab is inherited by both reflected halves. In the second direction restrict to slabs already constant in the first coordinate. In the third retain the first two and in the fourth retain the first three. At the last constant word the grid is empty or full. The empty normalization and extensive upper bound give $W\le1$ in the two cases. Applying the one-axis implication back through the four restrictions gives $u(x)\le e^{Cn(x)}$. All four equalities between the total count and the corresponding sums over slab counts are proved on the Boolean grid.

**Return.** Now suppose the scaled physical reading on every array has modulus at most $e^{CM}$, and the heat reading differs from it by at most $\eta\ge0$. Then the heat modulus is bounded by $e^{CM}+\eta\le e^{CM+\eta}$. Applying the preceding result at cost $C+\eta/M$ and returning once gives
$$
 |\mathrm{phys}(x)|\le \eta+\exp[(C+\eta/M)n(x)].
$$
On a single occupied tile, with $\eta\le e^{-w}$, $w\ge0$, coefficient divisor $D$ and microscopic return error $R$, this gives
$$
 |F_N|\le R+D(e^{-w}+e^{C+1}).
$$
In **AP radius** the tile side is $b a_0$, $V_s/M=(bL^s)^4$, so the per-tile exponent $C=C_s(bL^s)^4$ is independent of the period. For two specified labels the divisor is $(16/r)^2$. The comparison must be valid for all arrays under this scaling. A comparison at a single initial tile cannot yield the premise on the descendants.

**Delay.** Put $y=x+N\ell$, $t=\lfloor\log(\log y)/(8\log L)\rfloor_+$, $J=C'V_0$ and $a=1+x+w_0$, with $L\ge2,\ x,\ell>0$. For $\log y\ge1$ one has $t+1\le L^{4t}$ and $L^{8t}\le\log y$. Thus
$$
 J(a+t\ell)L^{4t}+w+t\log2
 \le [J(a+\ell)+w+\log2]\log y .
$$
For a fixed period and fixed $w\ge0$, the right side is eventually at most $N\log2$. The proof uses $\log y=o(y)$ and $y\le N(x+\ell)$ for $N\ge1$. This proves the sufficient threshold in *comparison_delay* for **AP radius** (4), hence an error at most $e^{-w}$. Intersect with the separate onsets for division, allowed geometry and microscopic return. The physical bound on $R$ in AP radius lines 413–429 is still required. The proof does not make these onsets independent of volume.
