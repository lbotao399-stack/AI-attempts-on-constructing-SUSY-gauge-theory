# All spatial Ward origins from twelve adjoint columns

On the original thermal $6^4$ Wilson lattice, the eight-column [forward calculation](spatial_ward.py) produces the average over any one set of origins. Twelve adjoint columns give all 216 individual rows on the same gauge field at one mass.

For each of the three original sink rows in [the physical measurement](ward_sample.py), include its time weight in the row: the indicator at $t=2$ for the mass insertion and half the difference of the indicators at $t=3,1$ for each of the two current insertions. Denote this weighted four-row matrix by $L$. Write $D_W$ for the original Wilson matrix, including its antiperiodic time seam. Since $D_W^\dagger=\gamma_5D_W\gamma_5$, the four columns needed for this sink are
$$
 (D_W^\dagger)^{-1}L^\dagger=\gamma_5D_W^{-1}\gamma_5L^\dagger .
$$
Taking the adjoint and restricting to the twelve spin-color coordinates at a time-zero origin $y$ gives exactly the corresponding block of $LD_W^{-1}$. Multiply it on the right by the original electric or magnetic source clover at $y$, retain the Majorana minus sign, and take the original two traces with $1,\gamma_0$. Their sum over the electric and magnetic clovers gives the full probe. This is the original source order before the spin trace. All $3\cdot4=12$ columns use one Hermitian Schur factorization per mass. It also supplies the original Pfaffian orientation and magnitude. [Adjoint contractions](ward_origin_orbit.py)

**The four-origin sampler as a source of all-origin fields.** The four original source coordinates form the spatial translation subgroup $\{(0,0,0),(0,3,3),(3,0,3),(3,3,0)\}$ modulo six. Its 54 cosets partition the slice. The twelve-column solution supplies every coset mean and the all-origin mean. With $m$ the center of the three measured masses, write $W_4$ for the original positive four-origin envelope, $W_{216}$ for its all-origin counterpart, and $\overline{W_4}$ for the equal average of the 54 coset envelopes. Convexity of the maximum of absolute values and the inclusion of the oriented vacuum $P_{m'}$ in each maximum give, pointwise,
$$
 \sum_{\substack{m'\in\{m-1/5184,m,m+1/5184\}\\\mathrm{measured\ masses}}}|P_{m'}|
 \le W_{216}\le \overline{W_4}.
$$
The sum on the left also bounds $W_4$ from below. With $d\mu$ the original pure Wilson probability, a uniform spatial translation of an equilibrium four-origin field has density $\overline{W_4}/\int W_4\,d\mu$ relative to $d\mu$. Accept that translate with probability $W_{216}/\overline{W_4}$ on the positive support. The accepted density before normalization is exactly $W_{216}/\int W_4\,d\mu$. Thus the acceptance probability and a lower bound are
$$
 \frac{\int W_{216}\,d\mu}{\int W_4\,d\mu}
 \ \ge\ \frac{\int \sum_{\substack{m'\in\{m-1/5184,m,m+1/5184\}\\\mathrm{measured\ masses}}}|P_{m'}|\,d\mu}
                {\int W_4\,d\mu}.
$$
The right side is the stationary four-origin mean of the sum of the three absolute stored vacuum marks. For invariant observables the random translation can be integrated out. This rejection identity concerns one-field marginals. Independence of accepted fields requires independent inputs.

For each elementary channel write $X_4$ for the undivided four-origin mark and $X_{216}$ for its spatial average. Conditional on the translation orbit of a four-origin equilibrium field, the cosets have probabilities proportional to their $W_4$. Cosets with zero weight also have $X_4=0$. Consequently
$$
 \mathbb E_4\!\left[ X_4/W_4 \mid \text{spatial orbit}\right]
 = X_{216}/\overline{W_4},\qquad
 \operatorname{Var}_4(X_4/W_4)
 -\operatorname{Var}_4(X_{216}/\overline{W_4})
 =\mathbb E_4\!\left[(X_4/W_4-X_{216}/\overline{W_4})^2\right].
$$
This preserves the four-origin normalization for all projected channels and therefore the fitted Ward ratios whenever the denominators are nonzero. The variance identity applies to one equilibrium draw. Computing the right-hand mark on an old draw requires its gauge field or all translated source rows. The stored summaries alone give the vacuum lower-bound statistic.

For a full-probe Ward ratio with nonzero fitting determinant, this projection also minimizes the variance relative to independent thinning of the same proposal stream. Use independent stationary four-origin proposals followed by independent uniform translations. Let $g$ be the ratio of the two physical determinants as a function of the elementary integral vector, and let $X_{216}$ now denote this vector of undivided marks. The differential $Dg$ below is evaluated at $\int X_{216}\,d\mu$. Both determinants have degree two, so $Dg[\int X_{216}\,d\mu]=0$. With common scale $\int W_4\,d\mu$ the projected elementary estimator is $X_{216}/\overline{W_4}$. Its thinned counterpart is zero on rejection and $X_{216}/W_{216}$ on acceptance. Conditional expectation at the same proposed field sends the latter exactly to the former. Applying the differential and the independent-sample delta method gives the excess asymptotic variance of the thinned ratio per proposal,
$$
 \left(\int W_4\,d\mu\right)
 \int \big(Dg[X_{216}]\big)^2
 \left(\frac1{W_{216}}-\frac1{\overline{W_4}}\right)d\mu \ge 0.
$$
On a zero envelope the corresponding squared-mark quotient is taken as zero. The common elementary mean under the two procedures is $\int X_{216}\,d\mu/\int W_4\,d\mu$. Homogeneity evaluates the derivative there as $(\int W_4\,d\mu)Dg$, giving the displayed scale. Dividing the thinned sample sum by the random number accepted cancels from its fitted ratio. The elementary estimators are bounded and the nonzero fitting determinant gives differentiability at the limiting vector. This comparison uses independent inputs and the same number of proposals.

Both positive probabilities dominate the same measure with density equal to the sum of the three absolute Pfaffians divided by $\int W_4\,d\mu$. Indeed $\int W_{216}\,d\mu\le\int W_4\,d\mu$ by translation invariance. Their total variation distance, in the convention $\sup_A |\Pr_4(A)-\Pr_{216}(A)|$, is bounded by one minus the mass of that common measure. Passing both fields through the same [normalized October transition](../../october/OctoberOutputComparison.lean) pushes forward the common measure with its mass unchanged. For two independent replicas its product gives the square of the same common mass.

On $2^4$ the [numerical replay](check_origin_orbit.py) compared all eight origins with independent full-matrix inverses at $m=-7/8,-3/4,1/8$. On $4^4$ it compared two translated quartets and the full slice against the eight-column forward solve at the same masses. On $6^4$ with seed 620006 and $m=-7/8$, the maximum absolute discrepancy in those three forward comparisons was below $6\cdot10^{-16}$. Translating the gauge links and all 216 individual rows gave a maximum discrepancy below $2\cdot10^{-15}$. Use `python3 -B check_origin_orbit.py --pilot-side` with one BLAS thread.
