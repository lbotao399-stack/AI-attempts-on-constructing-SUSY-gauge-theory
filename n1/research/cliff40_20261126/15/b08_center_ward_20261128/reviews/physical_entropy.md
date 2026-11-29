# Specific entropy of the original Wilson and positive Majorana laws at prescribed running mass

Independent reviewer OpenAI Codex, 29 November 2026. Wilson–Majorana B08, issue 149. Work on the original periodic $N^4$ gauge lattice with thermal spin seam, $V=N^4$, $\beta=4\log N/\kappa$ for fixed $\kappa>0$, and $0\le m\le1/2592$. With product probability Haar measure $dU$, elementary plaquette energy $E=\sum_p(1-\operatorname{tr}_{\mathbf2}U_p/2)$ and original oriented vacuum $P_m=\operatorname{Pf}(CD_m)/\operatorname{Pf}C$, the two physical probabilities are
$$
 d\mu=Z_g^{-1} e^{-\beta E}dU,\qquad
 d\nu_m=Z_m^{-1}P_m e^{-\beta E}dU .
$$
The finite hopping argument first gives the following bound at every sufficiently large cutoff, uniformly over this entire mass interval. The rooted resolvent improves the right side to $C_\kappa(1+\log\beta)^2/\beta$ in (6).
$$
 \frac{D(\nu_m\Vert\mu)+D(\mu\Vert\nu_m)}{V}
 \le C_\kappa\,\beta^{-1/3}.
 \tag{1}
$$
Here $D(\nu\Vert\mu)=\int\log(d\nu/d\mu)\,d\nu$ uses the normalized probabilities. The [earlier October path comparison](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/october_all_depth_sea_pressure_review.md) gives the stronger fixed-mass rate $o(1/\beta)$ and a diagonal shrinking-mass schedule. The present bound applies to every prescribed positive sequence and to zero mass. The [prior clipped-pressure result](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/full_absolute_curvature_law.md) already gives vanishing forward specific entropy and local Maxwell curvature marginals in the stated absolute ensembles.

**A rooted hopping trace in the original links.** Use $B=(4+m)I-D_m$ and $W=(4I+B)/8$. The four directional hopping operators have norm one, so $\|W\|\le1$. For $1\le k<N/8$, where $I$ in the argument of a trace denotes the identity link field, one has the deterministic inequality
$$
 \left|\operatorname{Tr}W(U)^k-\operatorname{Tr}W(I)^k\right|
 \le C k^4 E(U).                                             \tag{2}
$$
To prove it, partition each cyclic axis into intervals of lengths between $k$ and $2k$. For each product box $Q$, extend all four intervals by $k$ sites at each end. All length-$k$ walks from $Q$ are inside this enlarged nonwinding coordinate chart, which has at most $C k^4$ sites. Trivialize a sorted-coordinate tree rooted at its low corner. A remaining unit link in direction $\mu$ differs from identity by the product of conjugated elementary plaquettes obtained by sliding that unit step past the steps in the later coordinate directions. There are at most $16k$ such swaps. Backward links use the inverse path. If $R_e$ is a tree-framed adjoint edge rotation, choose a real skew logarithm $A_e$ of minimum rotation angle. Unitary telescoping, Cauchy–Schwarz, $\|U_p-I\|^2=2(1-\operatorname{tr}_{\mathbf2}U_p/2)$ and the chord-to-angle bound give
$$
 \|A_e\|^2\le Ck\sum_{p\ \mathrm{in\ the\ strip}}(1-\operatorname{tr}_{\mathbf2}U_p/2).
$$
Compare the identity with the links $\exp(tA_e)$ on the enlarged chart, setting all other links to identity, and retain the original thermal signs. The localized trace $\operatorname{Tr}(\Pi_Q W(1)^k)$ with the orthogonal site projector $\Pi_Q$ equals its value on $U$, by gauge covariance and finite hopping range. At $t=0$ its first derivative vanishes: each term has one traceless infinitesimal color generator and scalar identity color transport everywhere else. At every $t$, $\|W(t)\|\le1$. The first derivative of the stencil has squared Hilbert–Schmidt norm at most $C\sum_e\|A_e\|^2$, since each nearest-neighbor block has fixed spin-color dimension and fixed multiplicity. Its second derivative has trace norm at most $C\sum_e\|A_e\|^2$ by the triangle inequality on individual edge blocks. In the second derivative of the localized power, the $k$ single-second-derivative terms are bounded by that trace norm; the $k(k-1)$ double-first-derivative terms are bounded by the squared Hilbert–Schmidt norm. The undifferentiated powers and $\Pi_Q$ are contractions. Taylor integration costs at most $Ck^2\sum_e\|A_e\|^2$ on this box.

Sum over the boxes and average this inequality over all translations of the entire partition and its chosen charts. The left side of (2) is translation invariant, including the seam via signed spinor translation. Each plaquette occurrence of a fixed orientation averages to at most $E(U)/V$. There are at most $CV$ enlarged-box edge occurrences in total and at most $16k$ strip plaquettes per edge. Hence the translated bound on the sum of squared edge angles is $C k^2 E(U)$. This proves (2) with no maximum-over-box loss.

**Physical energy and inverse moments.** Under either of the two displayed probabilities,
$$
 \mathbb E E\le C_\kappa V/\beta,\qquad
 \mathbb E s^{-1}\le C_\kappa(1+\beta),\qquad
 s=\lambda_{\min}(\operatorname{Re}D_0).
 \tag{3}
$$
The first estimate follows by Jensen at half stiffness with the same sea insertion. The Wilson tree-ball lower and open-chain upper partition bounds and the uniform physical-to-pure partition comparison give a logarithmic ratio at most $C[V+(N^3+1)\log\beta]$. These apply uniformly on the stated transfer mass cap. [Original partition comparison](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/physical_running_pressure.md)

For the second estimate the tested Hermitian operator is always the *massless* one. In the [one-link bound](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/ward_ensemble/bare_wilson_plaquette_gap.md) the extra conditional weight is the norm of a polynomial of degree at most 24 in the original compact link, uniformly in all its coefficients. For $m\ge0$ this includes the scalar $P_m$, since its orientation is nonnegative by continuation, as well as the constant one for $\mu$. The conditional two-plaquette estimates, hence the microscopic and box tail inequalities for $s$, remain identical for these choices. Integrating those two inequalities gives (3) by the [massless inverse-moment proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/ward_ensemble/bare_wilson_inverse_moments.md). Thus $s>0$ almost surely under $\mu$, including at zero test mass. The two measures are equivalent.

**The expected trace tail.** Write $r=8/(8+m)$. Whenever $s>0$,
$$
 \frac{\log P_m(U)}V=6\log(8+m)
  -\frac1{2V}\sum_{k\ge1}\frac{r^k}k\operatorname{Re}\operatorname{Tr}W^k .
$$
For $m=0$ the eigenvalues of $W$ lie strictly inside the unit circle on $s>0$, by $|1-z/8|\le e^{-\operatorname{Re}z/16}$ for eigenvalues $z$ of $D_0$. This justifies the trace series there. For $k\le J=16N^2$ the [uniform heat calculation](uniform_hopping_pressure.md) bounds $|\operatorname{Tr}W^k|/(12V)$ by $2048/k^2$. At $J$, Schur diagonalization and the real-part heat majorant bound $\sum_j\exp[-J\operatorname{Re}z_j/16]/(12V)\le C/V$. Hence for $k>J$,
$$
 \frac{|\operatorname{Tr}W^k|}{12V}
 \le\frac C V\exp[-(k-J)s/16].
$$
Summing the geometric series beyond $J$, using $(e^{s/16}-1)^{-1}\le16/s$ and (3), shows that the expected per-site absolute log tail beyond any $K<J$ is bounded by
$$
 C\left[K^{-2}+\frac{1+\beta}{V N^2}\right].
 \tag{4}
$$
There is no factor $\log(1/m)$. All expectations and termwise subtractions below are absolutely integrable, including at $m=0$.

Set $L=\log P_m$. The normalization disappears exactly from the sum of the two entropies:
$$
 D(\nu_m\Vert\mu)+D(\mu\Vert\nu_m)
 =\mathbb E_{\nu_m}L-\mathbb E_\mu L.
$$
Center both short sums on the same free hopping polynomial. Equations (2)–(3) cost at most $CVK^4/\beta$ through degree $K$ since $r^k\le1$. Add (4) twice and take $K=\lceil\beta^{1/6}\rceil<N/8$. This proves (1). In particular, Jensen and the two entropy identities bound $V^{-1}\log(Z_m/Z_g)$ between the two actual intensive log-Pfaffian expectations. For comparison with the *full* free pressure, the flat thermal real-part floor is $1-\cos(\pi/N)\ge2/N^2$, making its own contribution above $J$ at most $C/V$.

**Original scalar mass insertion.** With the original Berezin normalization at fixed coupling the derivative of the log partition is $\mathbb E_{\nu_m}\operatorname{Re}\operatorname{Tr}(D_m^{-1})/2$. This includes the right derivative at zero: the finite partition is an integral of a mass polynomial, and the differential identity holds almost everywhere with the integrable bound (3). Differentiating the fieldwise series replaces $r^k/k$ by $-r^k/(8+m)$, and adds the common scalar derivative of $6\log(8+m)$. Equivalently this is the trace of the convergent geometric inverse series. For either $\rho=\mu$ or $\nu_m$, applying (2)–(4) without the summand factor $1/k$ gives
$$
 \left|\frac{\mathbb E_\rho\operatorname{Re}\operatorname{Tr}D_m(U)^{-1}
        -\operatorname{Re}\operatorname{Tr}D_m(I)^{-1}}{2V}\right|
 \le C_\kappa\left(\frac{K^5}{\beta}+\frac1K+
                         \frac{1+\beta}{V}+\frac1{N^2}\right)
 \le C_\kappa\beta^{-1/6}.
 \tag{5}
$$
In the free tail the thermal floor gives the displayed $N^{-2}$. The expectation under $\mu$ is the pure-gauge mean of the original Majorana mass insertion. Under $\nu_m$ it is the original dynamical partition derivative per site. This comparison contains no separated current or Ward-ratio sign.

**Improved rates from the rooted resolvent.** In fact the quantitative bounds in (1) and (5) can be replaced, respectively, by
$$
 C_\kappa\frac{(1+\log\beta)^2}{\beta},\qquad
 C_\kappa\frac{1+\log\beta}{\sqrt\beta}.                            \tag{6}
$$
Both are uniform down to zero bare mass. For $u>0$ let $G_u=D_u^{-1}$ and let $G_u^{\rm flat}$ denote the inverse on the identity field. The [twice-subtracted rooted resolvent](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/funded_ward_rooted_pressure.md) yields on *every* field, for $1/N\le u\le1$,
$$
 \frac{|\operatorname{Tr}(G_u-G_u^{\rm flat})|}{V}
 \le C\left(\frac{E}{V}+\frac1{N^2}\right)(1+u^{-1})(1+|\log u|).
 \tag{7}
$$
To see the dependence on $E$, tree-frame the diagonal at each root separately along coordinate-order shortest paths. At displacement $y$ away from a centered-coordinate cut, averaging the squared chord of a changed link over all roots costs at most $C d(y,0)^2 E/V$ by its plaquette strip. At the cut, $d(y,0)\ge N/2-1$ and the squared chord is at most a constant. Thus the cost at every displacement is bounded by $C(1+d(y,0))^2(E/V+N^{-2})$. This includes flat nontrivial holonomies. Use the exact first resolvent subtraction with a flat inverse at both ends and the second remainder with an interacting inverse between them. The color trace of the first changed hop is $\operatorname{tr}(R-I)=-\|R-I\|_{\rm HS}^2/2$ for a real orthogonal adjoint rotation $R$. In the second remainder, Hilbert–Schmidt Cauchy–Schwarz on its two outer factors leaves $\|G_u\|\le1/u$. The sum of the squared free kernels weighted by $(1+d(y,0))^2$ is at most $C(1+|\log u|)$ by the [free difference-quotient calculation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_anchored_normalization.md). These are the bounds in (7).

The singular-value counting function of $D_0$ at $0<v\le1$ is at most $CV(v^2+N^{-4})$: on its right low subspace the massless real Wilson part is bounded by $v$ in quadratic form, and its heat trace at $1/v$ bounds the resulting spectral count by min–max. There are no singular values below $s$. Integrating the count against $v^{-2}dv$ and $2v^{-3}dv$ from $\min(s,1)$ to one gives, respectively,
$$
 V^{-1}\operatorname{Tr}|G_0|\le C(1+s^{-1}/V),\qquad
 V^{-1}\|G_0\|_{\rm HS}^2\le C(1+\log^+(1/s)+s^{-2}/V).
$$
These upper estimates also hold at $u\ge0$, since $D_u^\dagger D_u\ge D_0^\dagger D_0$. The same inverse-moment argument proving (3) gives $\mathbb E s^{-2}\le C(1+\beta)^2$, and Jensen gives $\mathbb E\log^+(1/s)\le\log(1+\mathbb E s^{-1})$. Consequently the two expected bounds per site are $C_\kappa$ and $C_\kappa(1+\log\beta)$ for either target law. The free trace and free squared norm per site are bounded independently of $N$ by summing their thermal Fourier eigenvalues; near zero they have upper summands $C/|p|$ and $C/|p|^2$ in four dimensions.

Keep the probability law at its *target* mass $m$ throughout the auxiliary integration. At $u=1$, (2) summed with $(8/9)^k/k$ up to $k<N/8$ and the remaining geometric tail give $\mathbb E_\rho |\log P_1(U)-\log P_1(I)|/V\le C_\kappa/\beta$. Integrate (7) from $u=\max(m,1/\beta)$ to one, using (3). If $m<1/\beta$ use the preceding expected trace-norm bound on the remaining interval of length at most $1/\beta$. The fieldwise fundamental theorem of calculus and positivity on $s>0$ give the first bound in (6) even for the *mean absolute* intensive log-Pfaffian difference from the flat one under each law. The two-way relative entropy then obeys (6) by its exact difference of means. The normalized free-energy comparison, and the scaled expectation of the absolute log likelihood of $\nu_m$ relative to $\mu$ under either law, obey the same rate.

For the scalar insertion compare first at $u=m+\beta^{-1/2}$. Formula (7) bounds its expected absolute intensive trace difference from the free value by $C_\kappa(1+\log\beta)/\sqrt\beta$. Returning to the target mass costs at most
$$
 \frac{\beta^{-1/2}}V\|G_m\|_{\rm HS}\|G_{m+\beta^{-1/2}}\|_{\rm HS}
$$
on the interacting field by the resolvent identity, and the analogous free cost. The preceding squared-norm estimates prove the second assertion of (6), also with the absolute trace difference *inside* the expectation. This result supplies a single bulk scalar insertion at prescribed masses. The four-component temporal Ward estimator still involves separated sources and division by a different physical moment.

**October histories.** Evolve both inputs with exactly the same normalized recovered October gauge transition at each scale. On the whole path retaining the initial field, the likelihood is $P_m/(Z_m/Z_g)$ and each relative entropy equals its initial value by the chain rule. Retaining any subhistory, including the complete last output, contracts both entropies. In particular (6) is uniform in the number of steps in *incoming* site units. On a retained lattice with $V/b^4$ sites the entropy per retained site is bounded by $C_\kappa b^4(1+\log\beta)^2/\beta$. This tends to zero for $b=o(\beta^{1/4}/\sqrt{1+\log\beta})$.

For a path event of pure probability at most $e^{-aV}$, $a>0$, binary data processing gives physical probability at most $[C_\kappa(1+\log\beta)^2/\beta+V^{-1}\log2]/a$. The same inequality holds with the laws exchanged. For an all-depth likelihood statement reveal the history from coarse to fine: the conditional likelihoods are the pure-law martingale $L_j=\mathbb E_\mu[P_m/(Z_m/Z_g)\mid\mathcal F_j]$, with reciprocal a physical-law martingale. The pure probability of ever reaching $L_j\ge e^{aV}$ is at most $e^{-aV}$ by the maximal inequality. Apply the preceding entropy bound to this event, and exchange the laws for the reciprocal event. This controls the maximum extensive change in log likelihood at a prescribed mass, without a union bound over depth. A lower bound on either signed Ward readout or a cutoff-uniform denominator requires further source estimates.

**Two-sided likelihood moments at prescribed mass.** The same rooted comparison yields, for every fixed $a\in\mathbb R$, with the exact fine likelihood $L=P_m/\mathbb E_\mu P_m$,
$$
 0\le \log\mathbb E_\mu\exp(|a|\,|\log L|)
 \le C_{a,\kappa} V(1+\log\beta)^2/\beta .                          \tag{8}
$$
This includes $m=0$. It suffices to prove this bound with $\log L$ replaced by $\log P_m(U)-\log P_m(I)$: Jensen and the positive first moment bound the absolute change of the scalar normalizer by the same order.

For $u\ge0$ a right singular subspace of $D_u$ of singular values at most $v\le1$ has real massless Wilson part bounded by $v$ in quadratic form. Its dimension is hence at most $C(Vv^2+1)$ as above. The least singular value is at least $s+u$. Integrating the count against $v^{-2}dv$ gives the pointwise bound $\operatorname{Tr}|G_u|\le C[V+1/(s+u)]$. Consequently the absolute cost of integrating the trace in mass from $m$ up to $1/\beta$ when $m<1/\beta$ is at most $C[V/\beta+\log(1+1/(\beta s))]$. The free contribution costs at most $CV/\beta$ by its thermal Fourier bound. For $u\ge1/\beta$ integrate (7) up to one, and at one use (2) with the exponentially damped hopping series. Together these estimates give the deterministic bound
$$
 |\log P_m(U)-\log P_m(I)|
 \le C(1+\log\beta)^2\,(E+V/N^2)+CV/\beta
                  +C\log(1+1/(\beta s)) .                            \tag{9}
$$
The exponentially small hopping remainder at mass one is absorbed by $CV/\beta$. The term involving $s$ has no volume prefactor.

Exponentiate any fixed multiple of (9) and use Cauchy–Schwarz to separate the energy from $s$. For each fixed finite $p$ the pure-law [inverse-moment theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/ward_ensemble/bare_wilson_inverse_moments.md) gives $\mathbb E_\mu(1+1/(\beta s))^p\le C_{p,\kappa}$ at sufficiently large cutoff. For $b=C_a(1+\log\beta)^2<\beta/2$, the exact log moment of $e^{bE}$ under the pure law is $\log[Z_g(\beta-b)/Z_g(\beta)]$. Integrating the pure mean of $E$ over the stiffness interval bounds this by $C_\kappa bV/\beta$, since the same half-stiffness proof of (3) is uniform on $[\beta/2,\beta]$. Also $V/N^2\le V/\beta$ eventually. These bounds prove (8), including inverse likelihood moments of every fixed order without a positive mass lower bound.

Let $s_N$ now denote a probability-comparison speed with $V(1+\log\beta)^2/(\beta s_N)\longrightarrow0$. For any event $A_N$ on the full or retained October history, Hölder at exponent $q>1$ gives
$$
 \nu_m(A_N)\le[\mathbb E_\mu L^q]^{1/q}\mu(A_N)^{1-1/q},\qquad
 \mu(A_N)\le[\mathbb E_\mu L^{1-q}]^{1/q}\nu_m(A_N)^{1-1/q}.
$$
The same kernels preserve the initial likelihood on the full path. Thus the two event log probabilities divided by $s_N$ have equal limsups and equal liminfs, including $-\infty$, by first fixing $q$ and then sending $q$ to infinity. Moreover $L_j^q$ and $L_j^{-q}$ are submartingales under the pure law, and their final moments under the physical law are bounded by the corresponding shifted powers in (8) upon using the reciprocal likelihood martingale there. The maximal inequality gives a limsup of $-\infty$ at speed $s_N$ for the probability, under either law, of any revealed level satisfying $|\log L_j|>a s_N$, for any fixed $a>0$. The number of observed levels need not be bounded.

For a real, bounded path source $F_N$ of oscillation at most $C s_N$, apply the same Hölder bounds to $e^{F_N}$. The upper bound for the difference of the normalized log generating functions is $C/q+o(1)$, since $e^{qF_N/(q-1)}\le e^{\sup F_N/(q-1)}e^{F_N}$ and $\log\mathbb E e^{F_N}\ge\inf F_N$. Interchanging the laws gives the lower bound. Hence their log generating functions differ by $o(s_N)$, uniformly over such bounded sources. This concerns positive exponential tilts; it does not infer the sign of a signed Ward insertion from its absolute envelope.
