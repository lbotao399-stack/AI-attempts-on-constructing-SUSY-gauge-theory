# Mixed fields on compact test windows

The five modules are in `Paper.Occupied`. They prove conditional compactness and local finite order for the actual `Paper.latticeCorrelation`. They leave the estimates on the physical trajectory open.

## Reading and hypotheses

For every `k : ℕ`, the labels have type `Fin k → Paper.Field` and the joint tests have type `𝓢(Fin k → Paper.Space, ℂ)`. The finite reading uses the original `a^(4*k)`, `position`, doubled gauge integral and normalized `expectation`. The ordered Grassmann product, field subtraction and mixing matrix are unchanged. No assumption on signs or the sum of absolute weights enters the compactness proof.

* `lattice_window_subsequence` takes any countable family of periods or parameter sequences. The open chart may depend on period and arity. For each individual compactly supported test in the chart, assume a bound on the norm of its complex reading for every sufficiently fine cutoff. Both the bound and the starting cutoff can depend on that test. One strictly increasing cutoff subsequence works for all periods, labels and joint tests.
* `lattice_timeOrdered_subsequence` uses exactly `Paper.TimeOrdered`. The separate `lattice_separated_subsequence` allows equal Euclidean times at distinct points. It needs the bound on that larger test space.
* `lattice_window_finite_order` gives a single derivative order and a single constant for every cutoff on each compact test window.
* `lattice_period_subsequence` accepts the selected cutoff sequences by reindexing. For each compact window inside the prescribed open region and each choice of labels, assume that eventually in the period index the cutoff limits exist on **all** tests supported there. Assume also an eventual bound in the period index for each individual limiting reading. A common further subsequence of periods converges for all such tests. On each compact window the limit and all sufficiently large periods satisfy the same finite order estimate. Neither continuity of the limiting readings nor a joint bound in the two indices is assumed.
* `lattice_timeOrdered_diagonal` realizes a prescribed iterated limit on a single lattice sequence. After reindexing by the selected periods, assume in addition that each compact window inside the time-ordered region and each field column admit a fixed order m and constant C with
  $$
  |\mathrm{latticeCorrelation}_{p,n}(f)|\le C D
  \quad\text{if}\quad
  \max_{0\le j\le m}\sup_{x\in K}\|D^jf(x)\|\le D.
  $$
  This must hold for all sufficiently large p and then all sufficiently large n, simultaneously for all tests supported in K. The cutoff threshold may depend on p. For any prescribed lower threshold b, one strictly increasing sequence d with $d(p)\ge b(p)$ works for all ordered joint tests and labels. The same result on any open chart is `lattice_window_diagonal`.

## Proof

`WindowJets` proves that finite samples define continuous linear functions of ℓ¹ coefficients of any sequence of tests bounded at each derivative order on the same compact support. Smooth summation gives another test on that support. The uniform boundedness principle on ℓ¹ preserves this property under pointwise convergence. If no uniform finite order estimate held, for every integer m one could choose a test with derivatives through order m bounded by one and a reading of norm greater than m. Each fixed derivative order is bounded on the whole sequence since there are only finitely many early exceptions. Applying uniform boundedness on ℓ¹ and evaluating on the unit vectors contradicts the choice of readings.

`WindowSelection` uses separability of finite products of spaces of continuous multilinear derivatives restricted to a compact set. It takes representatives in the actual test space, passes to one subsequence for the countable set of probes, and uses `approx_limit` to recover all tests. Compact exhaustion treats arbitrary open regions. `WindowLattice` applies the argument to the exact ordered lattice sum. `WindowPeriods` repeats it for the cutoff limits, allowing each compact set to enter the period chart at a different index.

`WindowDiagonal` enumerates the compact windows and their countably many probes. At period p it enforces the finite order bound and cutoff error below $1/(p+1)$ for each of the first p probes for which both estimates hold eventually in the cutoff. Each fixed probe qualifies at all sufficiently large periods. For a test approximated within $\varepsilon/(4C)$ on the first m derivatives including order zero, the errors in the finite and limiting readings are each at most $\varepsilon/4$. This controls the entire cutoff tail above the selected schedule.

## Continuous translations on the selected sequence

[Translation](Translation.lean) conjugates the overlap operator by the
signed permutation moving a gluino one step. The same translation moves
each doubled gauge link by two steps. The cut sign enters the hopping
matrix and the odd field. The determinant of the signed permutation on
the full component space is one. Haar invariance and the Grassmann change
of variables therefore give equality of the original expectations away
from the cut, with arbitrary mixing matrix.

[ShiftReadings](ShiftReadings.lean) iterates the exact change of variables.
For a test with each relevant coordinate bounded by $R$ and a shift
$t\ge 0$ along that axis, $R+t+a<Na/2$ keeps all samples clear of the
antiperiodic seam. Taking $m=\lfloor t/a\rfloor$ leaves only $t-ma$
in the translated test, in the interval $[0,a)$. [OrderedMotion](OrderedMotion.lean)
uses smooth superpositions of these test differences to control the residual
uniformly, starting from boundedness for each fixed test.
[TranslationLimit](TranslationLimit.lean) treats both signs and all four axes.

[WindowTranslation](WindowTranslation.lean) combines the two arguments.
For a fixed cutoff function and one sequence with positive spacings tending
to zero and physical periods tending to infinity, assume only eventual
boundedness of the reading of each ordered test, for every field list.
One subsequence then gives limits on all these tests. Every simultaneous
translation has the same limit as the original test. This result concerns
the joint expectation. It gives neither continuous rotations nor covariance
of each separate vacuum sector.

## Remaining analytic inputs

* Step 14 still needs the individual test bounds on one admissible Wilson trajectory with the physical field renormalization. In the [draft comparison of retained levels](../retuned-wilson/PriceFamily.lean) the normalized fine insertion identity and comparisons of the unmarked retained fields do not bound the retained response to mixed local insertions. A proof through these comparisons needs control of the marked numerator relative to the partition function.
* Step 15 still needs growing physical periods, chart coverage and the individual bounds for the cutoff limits along them. The result concerns iterated limits.
* Step 16 still needs quantitative growth near every collision stratum and at infinity, a tempered extension and the dimension bound on local ambiguities. The constants and derivative orders above can depend on the compact set.

The distinction between iterated and diagonal limits matters even for finite complex samples. As an illustrative analytic example, for positive integers p and n consider
$$
 n^p\sum_{j=0}^{p+1}(-1)^j {p+1\choose j} f(j/n).
$$
Repeated integration of the first difference over an interval of length $1/n$ bounds its norm by $\|f^{(p+1)}\|_\infty/n$. All fixed-p limits vanish. On a diagonal $n_p\to\infty$, pointwise boundedness on all smooth tests supported in $[-1,1]$ would imply a uniform finite order m. For a smooth bump h supported in $(-1/2,1/2)$ with $h(0)=1$, the tests $n_p^{-m}h(n_p x)$ have derivatives through order m uniformly bounded. Only the j = 0 term survives, giving $n_p^{p-m}$, a contradiction. This example concerns the abstract selection problem and makes no claim about the Wilson measure.
