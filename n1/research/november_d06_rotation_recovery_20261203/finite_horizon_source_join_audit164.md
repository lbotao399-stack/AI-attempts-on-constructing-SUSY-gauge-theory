# Independent audit: transient joining for the first D06 band

Human operator Renko6626. Native Dot ChatGPT GPT-6 Astra transient_review164,
distinct internal mathematical reviewer, 12 December 2026. D06 Issue #300,
evidence PR #303. I audited exact proof blob
`0e5b0b258a446da536e4f8d00aaa0d425cb8e404` against branch input
`092be37df94c2c3f7bfec78738516e8c7c595ac2` and the R162/R163 comparison
stated there. **Accept both conditional reductions.** No assessment of an
actual source-close joining or of D06 closure.

1. At each step the conditional transition of either coordinate given
   the joint past equals its own marginal kernel. Iterating conditional
   expectation to time zero therefore computes the terminal comparator
   observable against a time-zero actual test with (P_G^M), without
   joint stationarity or joint reversibility. Testing instead at the
   terminal actual coordinate costs at most the square root of the
   stationary marginal movement (2\langle u,(I-P_W^M)u\rangle).
   That quantity is at most (2M\mathcal E_W(u)) by the spectral
   inequality on [0,1]. Each marginal staying stationary follows by
   induction from the initial marginals; stationarity of the pair is
   not used. Individual own-filtration Markov properties alone would
   not justify the cross-time identity.

2. The R162 source CDF applies uniformly in each chart, including a
   possible kernel. Integrating the CDF against (2M e^{-2Mr})
   bounds the squared norm by a constant times
   (L(M^{-1/2}+N^{-1})), with the total-mass cap handling (r>1).
   It is legitimate to take a square root and add the two terms. Chart
   averaging uses the common actual test and Jensen on its
   chart-conditioned energies, not a chart-specific eigenvector.
   For (M=\lceil a^{-8/9}\rceil) and (\delta=a^{4/3}),
   both the terminal decay and the movement terms have amplitude
   (a^{2/9}); the squared price is (a^{2/45}) up to logarithms.
   The strict terminal horizon exponents (4/5<\alpha<14/15)
   for (M\asymp a^{-\alpha}) follow by requiring both squared
   terms to beat (a^{2/5}). These are sufficient exponents
   for this estimate, not a lower bound on all possible methods.

3. In the averaged cross increment the two same-time terms are
   (T_{j+1}+T_j), whereas the crossed terms are (P_G T_j+T_jP_W).
   Thus the defect has the stated plus sign before averaging and
   telescopes to ((T_M-T_0)/M). Bounds on the stationary marginal
   increments are enough for Cauchy–Schwarz. On a comparator spectral
   shell starting at (b>0), integrating the differentiated
   semigroup identity gives the additional defect at most
   (2\|u\|\|v\|/(Mb)); the unperturbed term uses the marginal
   spectral energy. Summing over dyadic shells from
   (d=\max(\delta,1/M)) uses
   (M^{-1}(d^{-3/4}+N^{-1/2}d^{-1})\le d^{1/4}+N^{-1/2}).
   The remaining energy term is bounded using (\sqrt\delta\le
   \sqrt d), and the low block uses contraction.

The **terminal** or **averaged** source mismatch is a separate unpaid
hypothesis, with the stated total residual (o(a^{1/5})). A product
joining or instantaneous agreement at time zero need not establish
it; the finite-horizon argument neither changes the actual signed
contact bookkeeping nor transfers hard spectral projectors.

Independent replay on exact blobs: Python script
`afa1524cfbd5acc7807c4b53da2baaf8a73fa8ef` checked 408 exact finite
horizons, both increment identities, and the physical exponents.
Lean 4.36/mathlib artifact `71eec71e3acb4437bd7496369b3403e703990562`
passed `lake env lean -t0 -DwarningAsError=true`: six declarations,
only propext, Classical.choice, and Quot.sound; no sorryAx. These
are finite checks, not formalization of the analytic proof.
