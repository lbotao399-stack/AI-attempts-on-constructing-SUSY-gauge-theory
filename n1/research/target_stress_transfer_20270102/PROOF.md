# Proof and physical scope

Use the same representation $U$, the same heat family and the same finite nonempty list throughout. All results below use the closed bands of $U$. The calculations refer to [§2 of the January 1 argument](../overlap_adjoint_20261205/overlap_ward_rapid_jan01.md). The application still needs its original physical inputs, including the identification of the components on the same sector.

## 1. Two directions of transfer

Let $T_i(E)$ be the point compression constructed by [undoing the two heat factors on the band](../target_stress_decay_20270101/README.md). Its norm is at most $B(E)$. The coherences include cutoffs at atoms. On $P_F H$ write $H_F$ for the bounded time generator and $P_{\mu,F}$ for the four bounded generators. [Edges](TargetStressTransfer/Edges.lean) proves
$$
 \|P_{\mu,F}v\|\le u\|v\| \quad(v\in P_uH),\qquad
 \|H_Fv\|\ge b\|v\| \quad(v\in P_FH,\ P_bv=0)
$$
for the corresponding positive cutoffs below $F$. Take $0<u<b\le F$ and $X=(1-P_b)K(F)P_u$, with $K(F)$ supported on the large band. Apply the second inequality to $Xv$ and the first to $P_uv$. The triangle inequality gives
$$ (b-u)\|X\|\le \|H_F X-X H_F\|. $$
All the projections commute with $H_F$. The exposed block of the commutator is thus the commutator of the exposed block. Iterating and applying the same argument to the adjoint gives [both orders](TargetStressTransfer/Orders.lean), with factor $(b-u)^{-N}$. We need no assumption that the field is Hermitian.

For $R=L/E$, integrate the translates of $T_i(F)$ against $f_i(x/R)$ and sum over $i$ to form $K(F)$. [OrbitDerivative](TargetStressTransfer/OrbitDerivative.lean) and [MatrixEntry](TargetStressTransfer/MatrixEntry.lean) give the derivative on matrix elements with phase $+i$ for time and $-i$ for space. [Parts](TargetStressTransfer/Parts.lean) transfers the derivative to the test. The bounded generators on the fixed band justify every fixed iteration. At the end use [Dilation](TargetStressTransfer/Dilation.lean) to get
$$
 \|\mathrm{ad}_{H_F}^{N}K(F)\|
 \le B(F)R^{4-N}\sum_i\|\partial_0^N f_i\|_1 .
$$
In particular the size at $E$ is at most $B(E)R^4\sum_i\|f_i\|_1$. Taking $u=E/2$, $b$ the lower edge of the higher block, yields $b-u\ge b/2$. The factor $2^N$ is included in [transfer](TargetStressTransfer/Profile.lean), once for each of the two estimates.

## 2. One low reading

Write $G(E)$ for the largest norm of a compressed momentum commutator. Let $h_R(x)=R^{-4}h(x/R)$ with $\int h=1$. By [Increment](TargetStressTransfer/Increment.lean) and [Deviation](TargetStressTransfer/Deviation.lean), the difference between $T_i(E)$ and its average against $h_{1/t}$ has norm at most
$$ 4G(E)\, t^{-1}\int \|x\|\,|h(x)|\,dx. $$
This uses a mean value bound for matrix elements and the four coordinate increments. Take the average as the initial reading, then the exact compression at every subsequent index. [resolve](TargetStressTransfer/Low.lean) proves the resolution condition by this one increment. Only the initial averaged estimate remains, with one fixed profile for all $0<t\le E\le e$.

## 3. Return to the smooth domain

[Native](TargetStressTransfer/Native.lean) identifies the compressed average of $T_i(E)$ with the original smeared smooth-domain field between band projections. It uses the two inverse heat factors on the same band. [Graph](TargetStressTransfer/Graph.lean) commutes the spectral cut with momentum powers and proves convergence through a fixed outer field using its energy estimate. This justifies both orders of the product with a growing intermediate cutoff. In [from_plateau](TargetStressTransfer/Action.lean), first remove that intermediate cutoff for a fixed test, then take the test width $1/(n+1)$ to zero. The limiting multiplier on the commutator is $-z_{i\mu}$ times the translation phase, of absolute value one.

The commutator is initially assumed only test by test. The following steps establish the required uniformity.

1. [Linearity](TargetStressTransfer/Linearity.lean) recovers linearity in the test by taking the limit of compressed readings on the common smooth domain.
2. [TestTopology](TargetStressTransfer/TestTopology.lean) controls each ordered reading continuously in the Schwartz topology, with the energy cost of the outer field. The same applies to [the difference](TargetStressTransfer/Difference.lean) for every fixed radius and vector.
3. In the closed space of tests supported in a fixed compact set, take for each natural $n$ the intersection of all kernels for real radii $R\ge n$, $R>0$, and all domain vectors. These are closed linear subspaces. The union covers the space by the assumed eventual equality, with one phase fixed before the test. [Category](TargetStressTransfer/Category.lean) finds a member with interior, hence the entire space. This is where the order of the quantifiers matters.
4. [Fixed](TargetStressTransfer/Fixed.lean) takes a common threshold for the finite component and direction set. The unit mass approximate identity there is also normalized in absolute integral. Its support stays in one compact set.

## 4. What follows

[Original](TargetStressTransfer/Original.lean) uses the resulting two estimates at the fixed transfer order selected by the previous packet. [Final](TargetStressTransfer/Final.lean) allows a further simplification of both low and heat readings. Complex polarization gives an operator bound at most twice the uniform diagonal bound. [MatrixTest](TargetStressTransfer/MatrixTest.lean) transfers the low test to the actual smooth fields. For the heat test the little-oh equivalence in the previous packet gives the required initial smallness at the spectral end.

The test profiles, the two initial estimates, the plateau on compact tests and the identification of the actual fields remain inputs. In particular neither the gap nor an eventual sector limit can be used to supply them in a proof of existence. This argument concerns one insertion. A separated **group** of insertions also needs the Euclidean collar, a rotation law including contact terms on the spectators, and the limit of its translated product.
