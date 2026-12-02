# Simultaneous angular comparison on a single retained RG history

Use the local positive \(W\) gauge reference on the proved angular mass interval. Sample the fine field once from its normalized law and then use the same normalized blocking kernels for all retained scales. Let \(r\) denote the original signed vacuum likelihood, and \(A_\xi,B_\xi\) the standardized original signed and comparator marked likelihoods in the fixed native order. For a controlled roster suppose
\[
 X=|r-1|+\sup_\xi|A_\xi-B_\xi|,\qquad \mathbb E_W X\le\varepsilon,\qquad |B_\xi|\le1 .
\]
The [local positive action](local_positive_gauge_action.md) gives \(\varepsilon\le Ce^{-c\beta^2}\) for its standardized source roster. These inequalities apply to the same native marks, before changing source basis. A separated roster can be normalized on its own deterministic envelopes if the comparison controls its normalized supremum.

If \(\mathcal F_j\) observes the path suffix from retained level \(j\) onward, \(M_j=\mathbb E_W[X\mid\mathcal F_j]\) is a nonnegative reverse martingale. The nested first-crossing estimate gives \(\Pr_W(\max_j M_j>\lambda)\le\varepsilon/\lambda\); no factor for the number of retained levels is required. On the complementary event, \(r_j=\mathbb E_W[r\mid\mathcal F_j]\ge1-\lambda>0\), and simultaneously for every level and row,
\[
 \left|\frac{\mathbb E_W[A_\xi\mid\mathcal F_j]}{r_j}-
 \mathbb E_W[B_\xi\mid\mathcal F_j]\right|
 \le \frac{\lambda}{1-\lambda}.
\]
Use the sum in \(X\) to combine the two terms in the numerator. A countable roster, or a separable compact roster with continuous row dependence, permits a single measurable uniform version, including a retained-data-dependent selection. For a linear combination with coefficients measurable in the retained data, multiply the right side by their \(\ell^1\) norm in the standardized roster. Generated source atoms therefore require a separate quantitative transport budget. Taking \(\lambda=\sqrt\varepsilon\) gives a common typical event with exponentially small error. For the original two independent Ward histories apply this on each separately; retain both conditional signed denominators.

On a Markov path the suffix condition can be replaced by the single current state because the genuine future is conditionally independent of the fine state. For a history-dependent map, use the suffix or an augmented sufficient state, not an assumed new Markov marginal. This result compares retained scales on one initial history; it does not couple different UV depths, prove a nonzero odd norm, or extend the angular reference to the actual critical trajectory.
