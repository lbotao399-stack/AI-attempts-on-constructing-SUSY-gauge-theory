# The physical complex immediately above weight four

Use the hypotheses (a),(b) of [physical.md §1](../overlap_quantum_supercharge_rigidity_20261229/physical.md) on every required fixed finite cut and the same filtered cancellation and field hypotheses as its Theorem 9. Let $E$ be the cohomology on the physical associated graded. We write $b$ for the number of even letters in the limiting jet basis and $r$ for ghost number. Thus $N=2n+r$, the derivative cost is $N-2b$, and the physical charge is $-r\bmod 4$. Retain the unit.

**Result.** At left weight $9/2$ there are exactly two lines of $E$, both opposite-spin scalars. Denote them by $U,V$ at $(N,r)=(14,5),(16,7)$. At weight $5$ the entire $E$ vanishes. These statements do not assume a condensate or a multiplication on $E$.

On passing to physical cohomology the dimensions at $4$ and $9/2$ agree, even if the condensate vanishes. With the additional filtered chiral action and nonzero square in [tower.md](tower.md) these dimensions are simultaneously zero or simultaneously two. Under the product hypotheses and $p\ne0$ or $u=0$ of [weight-four.md](weight-four.md) with $\xi\ne0$, only $1,S$ remain through weight $11/2$ by the additional calculation of §4.

## 1. Which sectors enter

By [the current ray bound (Y1)](../overlap_adjoint_20261205/current_rays_20261228/RAYS.md), the tree cohomology vanishes for $N-2b<c(r)$. Here $c(7),c(8),c(9),c(10)$ are $14,17,20,24$. The difference $c(r)-r$ is nondecreasing. Up to $2n=10$ one needs only $r\le8$. For $N\le16$ use [the physical table](../overlap_quantum_supercharge_rigidity_20261229/physical.md#3-the-calculation). Beyond it the entire possible support is
\[
 (N,r,b)=(17,8,0),\qquad (17,7,0),(17,7,1),(18,8,0).
\]
The first is at $n=9/2$, the rest at $n=5$. The table below eliminates all four. Its last row is used in §4. No enumeration of arbitrarily high engineering dimensions is needed.

## 2. Full-colour ranks

At fixed $N,r$ and highest weight $(N-w,w)$ for the dotted rotations, put $m_b=\dim A^r_{N,b}$ on that multiplicity space of colour singlets. Write $q_{r,b}$ for the computed rank of the tree differential **into** that space. Write $a_{r,b}$ for its rank with the columns $EDF$ adjoined as in [Incoming §1](../overlap_adjoint_20261205/current_rays_20261228/Incoming.md) and [Scale](../overlap_adjoint_20261205/current_rays_20261228/Scale.md). Thus the incoming lists have $r-1$ ghosts and $b+1$ even letters. All ranks are taken modulo $2147483629$.

Here are sums over $1\le w\le\lfloor N/2\rfloor$, counting each multiplet once. The identities hold separately at each spin. The last column records the additional outgoing rank counted at the target with one fewer even letter.

| $N$ | $r$ | $b$ | $m_b$ | $q_{r,b}+q_{r+1,b}$ | $a_{r,b}-q_{r,b}$ | outgoing increment |
|---:|---:|---:|---:|---:|---:|---:|
|17|7|0|16868|16868|0|0|
|17|7|1|24395|24385|9|1|
|17|8|0|9567|9566|1|0|
|18|8|0|21867|21861|6|0|
|19|8|0|45857|45839|18|0|

At $w=0$ the even letter is excluded by bidegree. Pure ghosts lie on one ray, where (Y2) gives an invertible Laplacian on positive-cost colour singlets.

For the rank argument, ordinary columns divided by the tree scale tend to $\delta$ columns. Physical list columns divided by the smaller scale tend to $EDF$. At either end choose columns with independent limits in the **target** of that differential. Independence persists for late levels. Different target $b$ give independent limiting spaces. This applies to the map into the middle and also to the map out of it. Omitted $b$ in the middle contribute their entire dimension to the sum of ordinary characteristic-zero ranks by (Y1). For the displayed $b$ use the sum of augmented incoming ranks and ordinary outgoing ranks, with one replacement. At $(17,7)$ use $a_{8,0}$ in place of $q_{8,0}$ in the outgoing sum. Its additional columns come from lists with $b=1$. The only spin where this changes the bound has $(N-w,w)=(10,7)$ and $a_{8,0}=1440$, $q_{8,0}=1439$. Thus the columns that count this increment are used only once in each rank bound.

In particular **no difference** of two modular ranks is taken as a characteristic-zero lower bound. The displayed differences cancel against ordinary ranks before comparison. After summation over $b$, each bound is a sum of ranks of full matrices in distinct targets. The sum of the two bounds exhausts the middle dimension. Square zero gives the vanishing. No decomposition by $b$ at finite physical normalization is needed.

### Reproduction

[upper.txt](upper.txt) records the output of the pinned [highest.cpp](../overlap_quantum_supercharge_rigidity_20261229/highest.cpp), with the column convention of its header. The last rank, using unvaried lists, is unused. The engine works with the kernel of raising on the indicated weight space, in both colour and dotted spin. Its modular ranks are lower bounds over the rationals. Indeed the kernels admit reduction from the localization at this prime. In each tensor product the two raising maps have the ordinary highest-weight decompositions there by the elementary $\mathfrak{sl}_2$ splitting (all highest weights and factorials in this range are below the prime). Symmetric and alternating powers split by the permutation idempotents. The same argument applies to the formal lists and the integer evaluation and variation maps commute with rotations. Equivalently one can project weight vectors to the highest component by the usual finite raising and lowering formula with denominators prime to this modulus.

[upper.py](upper.py) checks every dimension independently. The positive jets of a colour triplet have weights $(i,j,z)$ for $i+j>0$ and $z=-1,0,1$. Newton's identities count the exterior power at fixed $r$. For $b=1$ convolve with one triplet at $(i+1,j+1,z)$ for $i,j\ge0$. Take colour weight zero minus weight one and then dotted weight $w$ minus the count at $w-1$ in the second coordinate. The script verifies coverage and every rank sum. The full rebuild recomputes the matrices and checks the hash of the engine.

## 3. The physical arrows

The only changes of grade are $(N,r)\mapsto(N-4s,r+1-4s)$ with $s\ge1$. At $9/2$ there is no incoming source because $E_5=0$. The only possible outgoing maps are $U\to C_4$ and $V\to Z$ with $s=1$. The putative second target of $V$ would be $(8,0)$, absent. The two targets have no further outgoing maps by the same table. Thus each arrow removes one line at each of the two weights or leaves both. This proves the dimension equality, first at a sufficiently large cut and then in the directed union.

For $\xi\ne0$ the filtered action of $S$ pairs the two charges at each weight. In particular write $S_0U=tV$ and $S_0 C_4=u Z$ for the symbol, and $dU=a C_4$, $dV=b' Z$ for the first lowering maps. If the lines survive then both $u,t$ are nonzero by [the rank theorem](tower.md). If both arrows have rank one then $tb'=au$ by commutation with $S_0$. Hence $t=0$ is equivalent to $u=0$ in either case, and either vanishing suffices for lifting. Neither coefficient has been measured here. The alternative $p\ne0$ uses the binary derivation on $Y X$ as in [weight-four.md](weight-four.md).

## 4. Weight $11/2$ with a nonzero chiral square

There is a further consequence that requires no holomorphic product coefficient. At $2n=11$, the ray bound gives $r\le9$. The table through $N=16$ has nothing here. The remaining possibilities have $r=6,7,8,9$, in that order at $N=17,18,19,20$.

* For $r=9$, only $b=0$ is possible since $c(9)=20$. At $r=8$, only $b=0,1$ are possible. The $b=1$ summand has cost $17=c(8)$.
* The two minimum-cost summands contribute zero by [Incoming §3](../overlap_adjoint_20261205/current_rays_20261228/Incoming.md#3-a-general-consequence-at-minimum-cost). This uses the incoming rank bound at minimum cost. Neither pair $(9,20)$ nor $(8,17)$ is exceptional there.
* The $b=0$ summand at $N=19$ is covered by the last rank row of §2. The ordinary outgoing bound and the augmented incoming bound already exhaust it. Its incoming columns have limiting target $b=0$, independent of those used for the minimum at $b=1$.

Thus even before the first lowering differential there can only be $r=6,7$ at this weight. In particular the only possible physical charges are $2,1\bmod4$. Multiplication by $S$ on final cohomology would have to take these to $0,3\bmod4$ respectively. Since it is invertible for $\xi\ne0$ under the chiral action hypothesis, the entire final space at $11/2$ vanishes. This argument does not claim to compute the graded lines at $r=6,7$. Combined with §3, under the same scalar criterion at weight four, it leaves just $1,S$ in all dimensions through $n=11/2$.
