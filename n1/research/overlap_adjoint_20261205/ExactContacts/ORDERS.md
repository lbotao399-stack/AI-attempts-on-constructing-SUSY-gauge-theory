# Massless vacuum bounds and the remaining orders

Here $n$ is the side, $V=n^4$, the pair count is $6V$ and the coupling satisfies $0\le\beta\le n^2$. Use the original four-antiperiodic regulator. Write $Q$ for the [integrated bare bilinear](../../mass_gap_u05_vacuum_disk_20261230/Moment.lean) and $Z_{\rm A}(m)$ for the denominator. See [the earlier volume estimates](../../mass_gap_u05_extensive_orders_20261231/README.md) for the original tests.

## A universal bound

For each allowed geometry the [gauge comparison](VOLUME.md) gives
$$
1 \le \frac{|Z_{\rm A}(1)|}{|Z_{\rm A}(0)|}\le C^V.
$$
The numerator here is the integral of the pure gauge density. The empty word gives the lower bound. For the absolute integral of a slot word, the same numerator bounds every length, including repeated slots. For the ordinary moment of order $0\le j\le6V$, the unnormalized cost is at most $j!2^{6V}|Z_{\rm A}(1)|$. [UniformExpense](UniformExpense.lean) applies these statements on a trajectory at each fixed physical period. In particular,
$$
|\langle Q^j\rangle_0|\le j!\,(64C)^V.
$$

## The logarithmic threshold

Let $s=\lfloor\log_2 n\rfloor$. Choose $k$ universally with $64C\le2^k$. At any fixed physical period $L$, the spacing $a$ satisfies $n=L/a\le a^{-2}$ eventually. For **each** fixed natural number $m$, [LogOrders](LogOrders.lean) gives, whenever $V\le msj$,
$$
(64C)^V \le 2^{kmsj}\le a^{-2kmj}.
$$
Thus the moment divided by $j!$ and the normalized absolute integral of any word of length $j$ satisfy the same power bound. For the words no cap on $j$ is required.

[LogWords](LogWords.lean) reduces the original all-word estimate to word paths with $s j/V\to0$. For the moments use $j=2^{f(N)+1}$ at cutoff $N$, with $f(N)\to\infty$ and $s j/V\to0$. [LogTest](LogTest.lean) proves the exact equivalence between the original dyadic estimate and the following bound on **each** such path, with an integer $b\ge0$ allowed to depend on the path,
$$
\operatorname{Re}\langle Q^j\rangle_0\le j!\,a^{-bj}
\quad\text{eventually.}
$$
For the reverse implication [LogEscape](LogEscape.lean) uses failure at increasing exponents and increasing cutoffs. Outside this subsequence it fills the path with $f(N)=s$. The large-order estimate forces the capped orders on the subsequence to satisfy the required limit. The filling has $s j\le 2n^2$. The cap therefore disappears eventually. The original positivity comparison from later orders controls the fixed lower orders.

## Perturbations and one finite table

Write $S$ for a matrix perturbation of the overlap with distance at most $r$ in operator norm everywhere on gauge support. The probe and inserted functions have the integrability hypotheses in [UniformNear](UniformNear.lean). With $x=|Z_{\rm A}(1)|/|Z_{\rm A}(0)|$, the [two-quotient estimate](../../mass_gap_u05_extensive_orders_20261231/DoubleCost.lean) costs at most
$$
6 x^2 e^{6Vr}6Vr \le (18C^2\cdot64)^V r
$$
times the weighted word norm bound, provided the right side is at most one. This follows from $6V\le 64^V$ and $e\le3$. The perturbed partition has modulus at least $|Z_{\rm A}(0)|/2$. In particular there is a universal $0<c\le1$ for which the physical complex mass polynomial has no zero on $|z|\le c^V$.

Each row of the actual charge matrix has just one unit-modulus entry. [SparseCharge](SparseCharge.lean) proves
$$
\mathrm{weighted}(1,Q^j)\le (6V)^j\le e^{6V}j!.
$$
For the binomial overlap of depth $d$, use the uniform operator error $256(1023/1024)^d$. Choose an integer $k>0$ with
$$
256 (18C^2\cdot64)e^6(1023/1024)^k\le 1/2.
$$
[UniformTable](UniformTable.lean) proves that for all integers $\ell\ge0$ and $d\ge k(V+\ell)$ the finite partition has the same half-modulus floor. All words have absolute error at most $2^{-(V+\ell)}$ simultaneously. The error for every ordinary moment of order $j$ is at most $2^{-(V+\ell)}j!$. This holds on the same link integral, using the finite denominator for the finite expectations.

[LinearTest](LinearTest.lean) permits **any** sequence of depths eventually at least $kV$, including $kV$ itself. Substituting the resulting finite expectations on the sparse escaping paths above is equivalent to a fixed-power zero-free disk, the all-word bound, the bare test and the uniform matrix perturbation test at that period. An additive error of $j!$ is absorbed by raising the exponent $b$ by one. This equivalence does not prove the remaining bounds on those paths.
