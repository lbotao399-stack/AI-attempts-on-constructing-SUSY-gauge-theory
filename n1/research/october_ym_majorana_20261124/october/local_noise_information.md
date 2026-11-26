# What a terminal Wilson loop retains of a signed fine source

Consider the original October $SU(2)$ outgoing gauge kernel. Its [marked noise law](OctoberMarkedNoiseLaw.lean) gives independent link noises conditional on the entire incoming field and the original shared tags. Write $z=\beta\,\mathrm{penalty}\ge0$ for the stiffness of this step, $Z$ for its published one-link penalty integral and $Q$ for a tagged prediction. In unit quaternion coordinates the one-link density relative to probability Haar is
$$
 \frac{\exp(z\langle u,Q\rangle)}{e^z Z},\qquad
 e^z Z=\frac{2}{\pi}\int_{-1}^{1} e^{zt}\sqrt{1-t^2}\,dt .
$$
Here the inner product is the real Euclidean inner product on the unit three-sphere. It equals half the real fundamental trace of $uQ^{-1}$. For a measurable observation, total variation distance between two conditional probabilities is one minus the integral of the smaller of their densities.

### Sharp overlap for prescribed link predictions

For $r$ distinct outgoing links, let $t_1,\ldots,t_r$ be independent first coordinates of Haar unit quaternions. Among all pairs of fixed prediction vectors the minimum overlap of the product densities is exactly
$$
 \frac{\mathbb E\exp[-z|t_1+\cdots+t_r|]}{(e^z Z)^r}.                     \tag{1}
$$
It is attained by antipodal predictions on each link. Every pair of actual incoming fields has at least this overlap after averaging the shared tags.

To prove (1), fix the other $r-1$ link variables. The two functions of the remaining link have the form $a\exp(z\langle u,Q\rangle)$ and $b\exp(z\langle u,Q'\rangle)$ for positive $a,b$. Write their minimum as the integral over positive levels of the indicator of the intersection of their two superlevel caps. At every level the Haar mass of the intersection is at least the positive part of the sum of the two cap masses minus one. Antipodal centers attain this bound at every level: the two inequalities are then opposite half-line tests on the same quaternion coordinate. Replacing the second center by the antipode in one coordinate at a time never increases the full overlap. The final minimum has the integral in (1). For mixtures, the minimum of two nonnegative numbers is jointly concave. Integrate that inequality over a pair of independent tag draws with the respective incoming likelihoods. This proof permits arbitrary correlations between the predictions on different bonds.

**Adjoint links.** After projecting to the adjoint group the one-link density, lifted back to the unit quaternions, is $\cosh(z\langle u,Q\rangle)/(e^zZ)$. The least overlap now occurs at orthogonal predictions. To see this, project the Haar quaternion onto the two-plane of the centers (use any containing two-plane for coincident projective centers). Conditional on its radius the polar angle is uniform. Modulo $\pi$ each superlevel set is an interval on a circle of circumference $\pi$. Orthogonal quaternion centers are diametrically opposite on this circle. For two intervals of any lengths this attains their smallest possible intersection. Applying the same level argument, then integrating the radius, proves the claim, also in each coordinate of a product. In particular the exact adjoint one-link overlap is
$$
 \frac{\mathbb E\cosh\bigl(z\min(|u_1|,|u_2|)\bigr)}{e^zZ},
$$
where $u_1,u_2$ are the first two real coordinates of a Haar quaternion. Their joint law is uniform area on the unit disk: in polar coordinates for the two orthogonal coordinate planes, the squared projected radius is uniform on $[0,1]$ and its angle is uniform. The even moment of order $2k$ of that minimum equals $4\int_0^{\pi/4}\sin^{2k}\theta\,d\theta/[\pi(k+1)]$. Integration by parts gives the rational recursion in the [checker](check_link_overlap.py).

These extremal pairs occur among the original October kernel rows even on an odd-period coarse torus. In the first row take every fine link equal to $1$. If the blocking ratio is $L$, take every positive fine link in the second row equal to the same diagonal $SU(2)$ element with eigenvalues $e^{\pm i\pi/L}$ for fundamental observations or $e^{\pm i\pi/(2L)}$ for adjoint observations. The field is periodic and flat. On the lifted patches the normalized parallel frame attains zero score and the positively weighted tags give the coherent straight $L$-step transport. For the two inputs the resulting predicted links are everywhere antipodal or orthogonal, respectively. This is a row supremum for raw link observations. Gauge-invariant incoming ensembles can obey sharper bounds. [Flat-field reduction of the original tag law](../wilson/averaged_gap/conditional_coarse_gap_review.md)

### Loop holonomy and signed sources

Write $d$ for one minus (1) at $r=1$. On a simple loop of $l$ distinct oriented edges, condition on the whole tagged prediction. Move the predictions past the independent central link noises by conjugation and use inversion symmetry on reversed edges. The holonomy law is convolution of $l$ copies of the one-link noise followed by the predicted holonomy. For any two initial probabilities, one convolution contracts their total variation by at most $d$. Indeed, keep their common mass and integrate the difference of the remaining two unit probabilities against the kernel. The difference of any two kernel rows has total variation at most $d$. Iterating and mixing over the tags gives a coefficient at most $d^l$ for the actual fine-to-loop observation.

For an observable of the adjoint holonomy apply the same convolution argument with the exact folded one-link overlap. At the measured $z=183/50$ the one-link fundamental overlap lies strictly between $81/1000$ and $82/1000$, and the adjoint overlap between $451/1000$ and $452/1000$. For a four-link plaquette the coefficients are consequently below $(919/1000)^4$ and $(549/1000)^4$, respectively. The simpler bound from the common Haar part $1/(e^zZ)$ of the folded density only gives $(745/1000)^4$. [Rational enclosures at all four cluster stiffnesses](check_link_overlap.py)

For a real integrable signed fine density $F$, write $\|F\|_1$ for its absolute integral and $\int F$ for its signed integral. Apply the preceding row bound to the normalized positive and negative parts and match their smaller mass. If $d^l$ applies to the observation, the absolute integral of its transported density is bounded by
$$
 |\textstyle\int F| + d^l\big(\|F\|_1-|\textstyle\int F|\bigr).          \tag{2}
$$
The adjoint coefficient may be substituted in (2) for an adjoint holonomy. This applies to the original unnormalized Pfaffian and any real marked cofactor, at every finite sea mass and volume. All earlier gauge pushes preserve the integral and contract the absolute integral by the [Lean transport proof](OctoberPushVariation.lean). Equation (2) concerns the observed holonomy after integrating its other outgoing links. A prescribed full terminal configuration is a different conditional law.

### Variance of the actual Ward marks

Under the [three-mass positive Ward envelope](../wilson/ward_ensemble/bounded_ward.md), include the bare Wilson weight in $W$ and take $A$ to be any one of its 57 normalized real observations. Then $|A|\le1$. For a terminal field $V$ with positive transported density, the optimal squared-error prediction of $A$ is $\mathrm{push}(WA)(V)/\mathrm{push}(W)(V)$. For any real trial value $b$, the difference of the two unnormalized conditional errors is exactly
$$
 \mathrm{push}(W)(V)\left(b-
 \frac{\mathrm{push}(WA)(V)}{\mathrm{push}(W)(V)}\right)^2 .
$$
[Lean identity and integrability hypotheses](OctoberWardConditionalEnergy.lean) · [Six theorem checks against both October libraries](ward_transport_replay.json)

In particular the centered conditional means form a reverse martingale along an original October history started from the normalized envelope. For consecutive fields, the later conditional mean is the conditional expectation of the earlier one by the Markov property. The sum, over any finite number of steps, of the mean squared changes equals the incoming variance minus the terminal variance, hence is at most one. For all 57 marks together the corresponding bound is 19: at each field the three per-mass maxima of the absolute normalized observations sum to one, so the sum of their squared components is at most 19.

A sharper estimate holds when the terminal observation consists of one loop. For any incoming probability, let $T$ take a centered square-integrable fine observation to its conditional expectation given that loop. The adjoint $T^*$ takes a loop observable to its conditional mean given the fine state. The positive self-adjoint operator $T^*T$ preserves constants. Its transition first draws the loop, then draws a fine state from the posterior for that loop. Its row total-variation coefficient is at most $d^l$ since the posterior step contracts total variation. For a bounded centered $A$, the oscillation (supremum minus infimum) of $(T^*T)^n A$ is therefore at most $d^{ln}$ times that of $A$, using essential bounds for posterior versions. By centering, its $L^2$ norm is bounded by the same quantity. Jensen's inequality for the spectral probability of $T^*T$ on the unit vector $A/\|A\|_2$ gives
$$
 \frac{\|TA\|_2^2}{\|A\|_2^2}
 \le\left(\frac{\langle A,(T^*T)^n A\rangle}{\|A\|_2^2}\right)^{1/n}
 \le d^l\left(\frac{\operatorname{osc} A}{\|A\|_2}\right)^{1/n}.
$$
Taking $n\to\infty$, then approximating by bounded centered observations, bounds the variance retained by the loop by $d^l$ times the incoming variance. The adjoint version follows with its folded coefficient. The bound is independent of total volume at fixed $z,l$. It controls the information in a terminal gauge probe; the signed mean and the two-current Ward denominator on the physical trajectory still require their own estimates.

### A four-link bound from the October character coefficients

For a loop of length $l$, the [original central convolution](../wilson/averaged_gap/terminal_cycle_sources.md) multiplies the Fourier component of irreducible dimension $d$ by $(I_d(z)/I_1(z))^l$, with $I_d$ the modified Bessel function. Use all integer dimensions $d\ge2$ for the fundamental group and only odd $d\ge3$ for its adjoint quotient. Write $K_z^{*l}$ for the published $l$-fold convolution density. For $z>0$, Peter–Weyl orthogonality and the dimension bound on characters give
$$
 \|K_z^{*l}-1\|_2^2=
 \sum_{\substack{d\ge2\\\mathrm{nontrivial\ irreducible\ dimensions}}}
 d^2\left(\frac{I_d(z)}{I_1(z)}\right)^{2l},\qquad
 \|K_z^{*l}-1\|_\infty\le
 \sum_{\substack{d\ge2\\\mathrm{nontrivial\ irreducible\ dimensions}}}
 d^2\left(\frac{I_d(z)}{I_1(z)}\right)^l .
$$
A mixture of translated rows retains both upper bounds by convexity. Its marginal output density is at least $1-\|K_z^{*l}-1\|_\infty$ for every prior on the fine input.

For a centered incoming observation $A$, subtracting one from each conditional density in the integral for the unnormalized output leaves it unchanged, since $\mathbb E A=0$. Cauchy–Schwarz in the input, followed by integration in Haar $v$, bounds its squared Haar norm by $\|K_z^{*l}-1\|_2^2\,\mathbb E A^2$. When the displayed denominator is positive, division by the marginal output density gives
$$
 \operatorname{Var}\bigl(\mathbb E[A\mid\mathrm{holonomy}]\bigr)
 \le \frac{\|K_z^{*l}-1\|_2^2}{1-\|K_z^{*l}-1\|_\infty}\operatorname{Var}(A).
$$
At $z=183/50$, $l=4$ the ratio is below $367/1000$ on $SU(2)$ and below $21/25000$ on the adjoint quotient. The [rational checker](check_link_overlap.py) bounds the Bessel sums through dimension 12. For dimensions $d\ge13$ it sums a geometric majorant using $I_{d+1}(z)/I_d(z)\le z/[2(d+1)]$, obtained term by term from the positive Bessel series. These cutoff-independent bounds apply to a single terminal plaquette observed under any of the normalized positive fine source laws at the stated terminal stiffness.

Optimizing over binary input distributions gives the [sharp four-link retained variance](binary_loop_variance.md), with separate rational enclosures for fundamental and adjoint holonomies.
