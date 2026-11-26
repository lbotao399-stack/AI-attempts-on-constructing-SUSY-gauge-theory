# Signed source graphs are not probability domination

This candidate check requests **one real marked-chart instance**, not the full C15 proof. Synthetic checks distinguish the original signed graph coefficient from latent-mode cancellations in the actual normalized law. The [pinned W5 Eq. (16)–(18)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/8014eea95b68db9e201be6f1b2e8929e86e68a15/n1/research/october_route_20261125/w5_soul_step/gauge/complete_grassmann_cluster_bounds.md#L242-L268) uses supplied labels, fixed supports and original conflict. In particular conflict implies overlap, not conversely. Repeated occurrences of the same label stay distinct in the potential graph.

## Small exact signed graphs

For an elementary gas with distinct labels and one activity variable per label, the coefficient of the product of all variables in the formal logarithm equals the alternating connected-subgraph sum. Independently summing the signed subgraphs and the normalized source partition formula gives:

| Original conflict graph | Signed coefficient | Unsigned number of spanning trees |
| --- | ---: | ---: |
| Three-vertex path | 1 | 1 |
| Triangle | 2 | 3 |
| Four-cycle | -3 | 4 |
| Four-clique | -6 | 16 |
| Three nodes with one edge | 0 | 0 |

If the potential graph is a tree the unique connected spanning subgraph is the tree itself, so the tree bound is attained. Cycles can reduce it, but don't establish a uniform improvement on a family containing trees. There is an induced arbitrarily long path example even for the actual full W2 footprint *overlap* graph: take indices \(u_i=(3i,0,0,0)\) at stride-3 placement; consecutive patches have relative index difference (3,0,0,0) and overlap, but nonconsecutive patches do not. The original W5 conflict graph is not automatically this overlap graph; to transfer the obstruction one must check conflicts among actual activities. Also the rooted absolute smallness criterion in Eq. (17) is an input to the signed-log theorem, not a conclusion recoverable from sign cancellation in Eq. (18). One cannot subtract values of different labels when estimating its nonnegative sum. Colors control conditional-event extraction under an explicit probabilistic premise, not the signs of its connected graph coefficients.

## A hidden Bernoulli cancels in some sources but not in the complete chart

Let \(B\) be a shared Bernoulli variable with \(\Pr(B=1)=p\) and \(\epsilon_1,\epsilon_2\) independent, symmetric signs independent of \(B\). With \(X=B\epsilon_1\), \(Y=B\epsilon_2\), the exact normalized source factor is
\[
 Z(t,u)=(1-p)+p\cosh(t)\cosh(u), \qquad Z(0,0)=1.
\]
The pair mixed derivative of \(\log Z\) at zero is zero. But \(X^2=Y^2=B\), and \(\partial_t^2\partial_u^2\log Z(0,0)=p(1-p)\), because the shared switch remains in conditional variances. Equivalently, the fourth-order connected response of \(X,X,Y,Y\) and two-point covariance of \(X^2,Y^2\) recover the same mode. At \(p=1/97\), the exact shared-indicator pair is \(96/9409\) and triple is \(9120/912673\), not zero. Distinct square-free centered independent marks may remove this mode for that particular coefficient, but repeated mark channels (or, in a joint exterior algebra, distinct physical odd tags yielding projected even composites) cannot be assumed absent. This scalar toy is not modeling the physical exterior algebra itself.

A practical first comparison is the conditional covariance decomposition
\[
 \operatorname{Cov}(F,G)=
 \mathbb E[\operatorname{Cov}(F,G\mid B)]
 +\operatorname{Cov}(\mathbb E[F\mid B],\,\mathbb E[G\mid B]).
\]
For the centered pair both terms vanish; for the two squares the second term is the whole result. If the actual model wants to exploit disappearance of a shared mode, it must show the appropriate conditional moments coincide between sectors or carry their different contributions with the full marked normalization. Setting the bad sector to zero changes the example's nonzero responses. This explains why a vanishing leading covariance or good local color does not establish a complete-norm or source-stable cancellation.

## Concrete one-real-input evidence packet

Pick one actual \(V\), one fixed physical/DEV source instance, two declared supported local insertions and one candidate even composite formed within the allowed chart. Do not change the physical radii or actual tags, and choose these before looking at the coefficient. Choose a real source instance such that the dependency question is testable: supports read-disjoint where a conditional product is proposed, or an overlap pair with a reproducible actual conflict. Record a tiny table with these fields:

| Check | Required evidence |
| --- | --- |
| Identity | Exact source commit, input fingerprint, scale, volume/boundary, coarse link field identity, real chart/radii, actual conditional normalizer as a number or certified interval. |
| Label/completeness | Original stable activity IDs, pre-existing conflict rows and witness paths/endpoints, fixed complete support and coverNumber, including marked, fine/coarse and tag reads. Preserve any background labels bridging the tested supports; a disconnected induced graph of only two selected labels does not prove global factorization. |
| Two weights | Actual tagged integral before a cutoff, matched bad-sector and good-sector numerator contributions under the same gauge law and denominator, and raw event masses. A zero-mass sector may omit normalized sector moments but cannot be silently dropped from lineage. |
| Ordered moments | Zero/first/mixed numerator Taylor coefficients with the separate ordered contact, and the second/fourth probe or the corresponding legitimate even composite projected into its true basis; report signed response **and** individual complete absolute prices. Show coefficient maps and verified truncation/error bounds. |
| Graph control | Independently compare the one fixed label graph's signed connected coefficient/normalized gas ratio for the selected Taylor index. Include a tree-like control and one cycle if naturally present, without adding edges. If a protected actual coefficient is nonzero while the proposed fully disconnected gas would force zero, flag the identity as a counterexample, not a bad-tail estimate. |
| Decision | Say whether cancellation survives both real-source probes and all recorded sectors, whether it needs normalized contacts or nonlocal/background labels, and what remains to pay in the original \(b_i\) and rooted sums. Do not infer a general zero from this input. |

No actual original-label per-instance data are supplied in this fixture; marks, sectors, pin, graph and normalization must all be independently bound on the next real input. Reproduce `python3 hit_signed_cumulant_fixture.py` (standard library, exact fractions).
