# Independent exact finite tag-cumulant algebra check

The weak-four coefficient of log E exp(T) is evaluated on the original leading marked law with ε,u,v formal, truncated at ε^5=u²=v²=0. This is a finite algebra check, not an actual stationary lattice coefficient.

A separate rational-arithmetic implementation expanded the full finite sum directly and compared the result to the complete cumulant formula. Each of 25 deterministic rational fixtures used six states, arranged into three tags with two states per tag, uniformly weighted. Each state had independently generated rational coefficients T_j(u,v) through j=4, including u, v and uv and the leading grade-zero marked terms (zero unmarked constant). We formed D(u,v) by normalizing the exact original grade-zero marked weights; then evaluated
```
E_D T4 + cum_D(T1,T3) + cum_D(T2,T2)/2
       + cum_D(T1,T1,T2)/2 + cum_D(T1,T1,T1,T1)/24
```
using the complete set-partition cumulant formula. All 4 marked coefficients of grade four (1,u,v,uv) agreed exactly with the direct log of the full finite sum in all fixtures. For each fixture, the exact outer log of the mean of exponentiated conditional tag logs was checked against the direct log in every one of the 20 truncated polynomial coefficients.

Results: 600 exact rational comparisons passed. Replacing the outer log by the average of conditional logs changed the grade-four uv coefficient in **25/25** fixtures. Hence outer tag cumulants are not generically optional, even when the unmarked grade-zero tag law is uniform. The finite counterfixtures are generic algebraic examples, not a claim of nonzero outer tag corrections for a particular physical lattice regulator.

This check also demonstrates why the degree bound for genuinely Wick-connected pieces must not be applied solely from connectedness of the enclosing tag cumulant. A complete native real source model must retain finite tag-overlap occurrences and all actual paired marks until an exact group-dependent cancellation is proved. No grading implication.
