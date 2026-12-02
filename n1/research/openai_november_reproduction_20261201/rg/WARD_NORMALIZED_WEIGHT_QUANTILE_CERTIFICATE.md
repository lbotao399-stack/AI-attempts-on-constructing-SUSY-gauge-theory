# Quantile witnesses for a normalized bounded common likelihood

The [interval-only determinant circuit](BOUNDED_WEIGHT_WARD_DETERMINANT_CRITERION.md) can be conservative when the same physical weight is a true probability-density ratio. Assume a positive base law, a real integrable response \(X\) with \(A=\mathbb E X\) invertible, and supplied constants \(0<a\le1\le b<\infty\) such that \(a\le r\le b,\ \mathbb E r=1\). Bounds on an unnormalized density cannot be reused unchanged after normalization. The case \(a=b=1\) is automatic. Write \(\theta=(1-a)/(b-a)\).

For each nonzero real \(v\), the possible vectors \(\mathbb E[rXv]\) form a compact convex set, by weak-star compactness of the bounded constrained set of multipliers. In particular it excludes zero iff there is some unit \(l\) such that \(\inf_r\mathbb E[rY]>0\), \(Y=l^\mathsf{T}Xv\). The infimum has the exact form
\[
 a\mathbb E Y+(b-a)\max_{\lambda\in\mathbb R}
 [\theta\lambda-\mathbb E(\lambda-Y)_+].
\]
Indeed \(r=a+(b-a)t,\ 0\le t\le1,\ \mathbb E t=\theta\). The inequality \(t(Y-\lambda)\ge-(\lambda-Y)_+\) gives the bound; taking \(t=1\) below the lower-tail \(\theta\)-quantile, \(t=0\) above, and fractional at the threshold atom attains it. The endpoint cases \(\theta=0,1\) have no freedom. Exclusion for every \(v\) gives robust determinant sign by connectedness; necessity follows as in the interval-only case.

If \(\|X\|\le B\) and \(v,l\) are unit, take \(|\lambda|\le B\). The hinge is \((\lambda-Y+|\lambda-Y|)/2\), for which the [even-moment certificates](WARD_BOUNDED_WEIGHT_EVEN_MOMENT_CERTIFICATES.md) apply with radius \(2B\) to the shifted variable \(Y-\lambda\). The max over \(l\), inf over \(r\), and net in \(v\) use Lipschitz constant at most \(B\), since \(\mathbb E r=1\). A cheaper sufficient test follows from \(\mathbb E(r-1)^2\le(1-a)(b-1)\) by expanding \((r-a)(b-r)\ge0\) and taking expectation. Hence
\[
 \inf_r\mathbb E[rY]\ge \mathbb E Y-\sqrt{(1-a)(b-1)\operatorname{Var}Y}.
\]
Neither certificate computes the actual moments.

The gain can be strict: for \(X=\operatorname{diag}(Y,-1)\), \(Y=1\) with probability \(0.9\), \(Y=-3.5\) otherwise, and \(a=0.5,b=2\), the worst *unnormalized* interval reweighting gives \(\mathbb E[rY]=-0.25\) and a zero is feasible. With exact normalization the same adversary can put weight \(2\) on negative outcomes, but must then put weight \(8/9\) on positive ones, yielding worst \(0.1>0\), so the determinant is negative throughout. This is an abstract fixture, not the evaluation of original Ward data.
