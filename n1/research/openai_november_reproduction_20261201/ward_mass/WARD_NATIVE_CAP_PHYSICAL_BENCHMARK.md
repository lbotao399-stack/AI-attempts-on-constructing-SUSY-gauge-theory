# Directed local benchmark for the near and far native Green subtractions

Use \(N=36,\ \beta=4\log36,\ \rho=\arcsin(1/56)\) and the prior literal fundamental magnetic \(q_3\) and adjoint \(xq_3\) leaves on the frozen flat four-staple half slice. Apply [the bounded Green subtraction](WARD_NATIVE_CAP_BOUNDED_GREEN_SUBTRACTION.md) to both actual center caps, dividing by the same complete uncut native one-link form. The quantity in the first column is the positive removed part; the original signed bad-minus-full correction is its **negative**. No propagated Fock/source endpoint has been replaced in an ambient conclusion.

| Leaf | True removed / uncut | Bounded Green comparator / uncut | True minus comparator / uncut | Proven \(7J\) budget / uncut |
|---|---:|---:|---:|---:|
| \(q_3\) | \(4.78001211456047\,10^{-4}\) | \(4.78003479144461\,10^{-4}\) | \(-2.26768841411\,10^{-9}\) | \(2.43569866576\,10^{-8}\) |
| \(xq_3\) | \(5.00662705449459\,10^{-4}\) | \(5.00665256631126\,10^{-4}\) | \(-2.55118166653\,10^{-9}\) | \(2.74027471495\,10^{-8}\) |

The table is rounded; [the outward 55-decimal verifier](check_ward_native_cap_physical_benchmark.mjs) certifies signs and returns raw intervals. The far-center part has sign minus for the first case (approximately \(-1.76268\,10^{-37}\)) and plus for the second (approximately \(+3.33881\,10^{-38}\)); it is retained despite its small size. The angular moments are integrated by the substitution \(\theta=\rho z,\ 0\le z\le1\), polynomial sine (through degree 48 in the normalized sine), cosine and exponential with remainder, and the exact \(36^{-8}\) far-center exponential. Beyond \(d=127\), majorize the positive Bessel tail geometrically. The checker bounds the cap moments' integrated polynomial error by a \(10^{-30}\) widening per moment, including the weighted character factor. These ratios are physical color-mark factors for a specified frozen staple, not an unrestricted Ward comparison.

## Fourth-moment comparison with a sixth-order residual

Write \(y=b\mathcal C\), \(u=\mathbf E[t^4]/(90b)\), \(\eta=\mathbf E[t^4]/(120b^2)\), \(B=\eta-1-3u\). The bounded symbol
\[
 H_2=\frac1{1+y}-u\frac{y}{(1+y)^3}
                +B\frac{y^2}{(1+y)^3}
\]
matches the exact cap coefficient through \(1-(1+u)y+\eta y^2\), including the linear Casimir term from the fourth angular moment. In the same cap ranges Jensen and the earlier second-moment lower bound give \(.3\le\eta<.51,\ 0<u<.000023\), hence \(-.701<B<0\) and \(0\le H_2\le H\) (multiply by \((1+y)^3\)). For \(d\ge2\) the mean sixth frequency moment is \(\mathcal C(3\mathcal C^2-12\mathcal C+16)/21\le\mathcal C^3/7\). The alternating Taylor bound through order four, together with \(\mathbf E[t^6]\le\rho^4\mathbf E[t^2]\), bounds the exact remainder for \(y\le1\) by \(.21y^3\). In \(H_2\), after subtracting the same quadratic, the rational remainder coefficient of \(y^3\) is
\[
 -\frac1{1+y}-u\frac{6+8y+3y^2}{(1+y)^3}
             - B\frac{3+3y+y^2}{(1+y)^3}.
\]
The two negative contributions total at most \(1+6u\) in modulus and the nonnegative contribution at most \(3|B|\); hence this coefficient has modulus below \(2.11\). For \(y\le1\) the combined error is bounded by \(38y^3/(1+y)^4\). For \(y\ge1\), \(|p_d|\le1.007/y\), \(H_2\le1/y\) and \((1+1/y)^4\le16\) give the same bound. The \(d=1\) case is exact. Thus \(|K_{\rm cap}-A H_2|\preceq38 A H(1-H)^3\), with the original far-center shift. Both the comparator and residual use at most four bounded Green convolution powers; the latter is positive as an operator.

The replay gives the respective true-minus-\(H_2\) residuals \(-1.43708\,10^{-11}\) and \(-1.67369\,10^{-11}\), with certified budgets approximately \(5.47023\,10^{-10}\) and \(6.36921\,10^{-10}\) in the same frozen norms. This reduces the previous local rigorous budgets by factors above 44 and 43, respectively; the full propagated Grams still have to be measured.
