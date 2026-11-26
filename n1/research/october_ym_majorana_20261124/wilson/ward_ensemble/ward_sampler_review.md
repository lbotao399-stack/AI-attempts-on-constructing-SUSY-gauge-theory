# Independent review of the finite Wilson–Majorana Ward sampler

The five sampler files in this directory implement the signed two-projection functional of [PR 75 §2, revision 41bcb5fb](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/41bcb5fb/n1/research/team_20261124/b08/README.md) with the spin and source conventions of [PR 81 Eq. (4), revision 43e9be57](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43e9be57/n1/research/wilson_compact_ward_root/README.md). At period $N=6$, separation $t=2$ satisfies $2\le t\le N-2$. The source gluino sits at the origin. The four source clover leaves have link endpoints on slices $5,0,1$. The two sink current slices are $1,3$ and the Ward variation has support on slice 2. PR 75 Lemma 1 applies.

**Spin and curvature.** With the ordered coordinate planes $\mu<\nu$, the code uses $\Gamma_{\mu\nu}=\gamma_\mu\gamma_\nu$, exactly as in PR 75. For either trace insertion $L=I,\gamma_0$ and source plane $Q=\Gamma_{\mu\nu}$, the spin part of each contraction with sink matrix $M$ is

$$
\operatorname{tr}(CLM D_W^{-1} C^{-1} Q^T)
=-\operatorname{tr}(LM D_W^{-1}Q),
\qquad C^{-1}Q^T C=-Q.
$$

The sink matrices implement $\chi,T_0,S_0$ in this order with $S_0=\gamma(F)\gamma_0\lambda$. The electric, magnetic and full sources occupy the three outer rows. The program sums the spatial slice, takes both unnormalized spin traces, and differences the entire current contraction with the factor $1/2$. In the fundamental convention $U=wI-i\,\boldsymbol v\cdot\boldsymbol\sigma$, the four oriented leaves contribute their vector parts divided by two to the clover coefficients in $T_i=-i\sigma_i/2$. Forward hopping uses $\operatorname{Ad}U$, backward hopping uses its transpose, and the forward and returning temporal hops have the same seam sign.

**Pfaffian.** Write $q=4+m>0$, and let $E,O$ denote the even and odd sites. The hopping blocks $H_{eo},H_{oe}$ include the minus signs and the Wilson projectors. The full Hermitian operator $\gamma_5D_W$ has odd diagonal block $q\gamma_5$, whose negative inertia is $6|O|$. Inertia means the number of negative eigenvalues counted with multiplicity. The even matrix formed by the code is $q$ times the Hermitian Schur complement,

$$
H=\gamma_5(q^2 I-H_{eo}H_{oe}),\qquad
n_-(\gamma_5D_W)=6|O|+n_-(H),\qquad
\det(\gamma_5D_W)=\det H.
$$

The determinant identity uses $|E|=|O|$. Real adjoint hopping preserves the spin antiunitary symmetry of square $-I$. Each sign change of one Kramers pair reverses the oriented Pfaffian. Positive heavy mass fixes the reference $n_-(\gamma_5D_W)=6(|E|+|O|)$. Thus the code's signed Pfaffian, normalized at $D_W=I$, has

$$
\operatorname{sgn}\operatorname{Pf}=(-1)^{(n_-(H)-6|E|)/2},
\qquad
\log|\operatorname{Pf}|=\tfrac12\log|\det H|.
$$

At $m=0$ every nonsingular draw has sign $+1$: the Hermitian part of $D_W(m)$ equals the nonnegative covariant Wilson Laplacian plus $mI$, so no zero separates any positive mass from the positive heavy-mass reference. The factorization's minimum pivot magnitude measures a factorization property. A certified bound on the smallest singular value requires separate information.

**Gauge update.** The exponent in each link accept/reject step is minus the change of the gauge action, with $\beta=4/g^2$. The direction of the fixed-angle left multiplier is uniform on the sphere, hence the multiplier and its inverse have equal law. The selected link fraction is independent of the field. On an even periodic lattice the two parallel links of any plaquette have opposite base parities. Every fixed direction/parity block therefore consists of conditionally independent, commuting reversible link updates. The adjoint of an ordered composition of the eight blocks is the reversed composition. A uniform permutation pairs every order with its reverse, so the full sweep is reversible for the Wilson law. The subsequent acceptance probability

$$
\min\{1,|\operatorname{Pf}_{-1/5184}(U')|/
           |\operatorname{Pf}_{-1/5184}(U)|\}
$$

therefore gives detailed balance for the absolute Majorana law at base mass $-1/5184$. Rejections retain the preceding field and record its projections.

**Signed estimand.** For each coupling separately, on the base absolute law the weight at mass $m$ is

$$
w_m(U)=\operatorname{sgn}\operatorname{Pf}_m(U)
\exp\{\log|\operatorname{Pf}_m(U)|-\log|\operatorname{Pf}_{-1/5184}(U)|\}.
$$

Multiply each conditional contraction by $w_m$ before taking its sample mean. Denote the resulting components by $\widehat c_i,\widehat\tau_i,\widehat s_i$. Their common normalization by the mean weight cancels from

$$
\mathfrak m=
\frac{\widehat s_2\widehat\tau_1-\widehat s_1\widehat\tau_2}
     {\widehat c_1\widehat\tau_2-\widehat c_2\widehat\tau_1}.
$$

Each retained time step counts, including repeated states after rejection. Endpoint rows use only steps carrying those measurements. At a fixed mass, the determinant of the normalized channels equals the determinant of the weighted means divided by the squared mean weight. This matters for absolute magnitudes even though the mass ratio is invariant. An exact base or endpoint kernel has product Haar measure zero because the thermal determinant is real analytic and nonzero at the cold configuration for these masses. Exact unnormalized insertions extend to such fields by their Grassmann minors. The code aborts on singular pivots or failed point-source residual checks.

**Finite checks.** The shipped $N=2$ check passes its free Fourier product, full Hermitian inertia, literal $C$ and $C\gamma_0$ contractions, staple identity and local gauge transformation. Its $t=0$ is an algebra check. An independent fundamental-matrix replay on $N=4$ changed 542 links across all eight blocks. The maximum action-price discrepancy was $2.74\times10^{-13}$, and both the maximum clover and adjoint discrepancy were $5.55\times10^{-16}$. On the exact $2^4$ two-flux fixture, skew elimination of the full $192$-dimensional $CD_W$ divided by the Pfaffian of $C$ gave the signs $+1$ at $m=1$ and $-1$ at $m=-5/4$. The corresponding differences from the Schur log magnitudes were $8.53\times10^{-14}$ and $1.42\times10^{-14}$, and the point-source residuals were below $2\times10^{-15}$. These masses test orientation on opposite sides of a crossing. [Independent replay](verify_ward_gauge_sampler.py)

**Scope.** Pure-gauge warmup does not prepare a stationary absolute-Majorana ensemble. A statistical endpoint comparison needs burn-in of the corrected chains, comparison of independent hot and cold starts, autocorrelation-aware *joint* uncertainties of the weighted contractions, weight and sign diagnostics, and control of the denominator. Nonzero endpoint determinants alone do not establish nonvanishing throughout the mass interval. PR 81 establishes its simple zero at sufficiently large fixed $N$ followed by sufficiently small positive $g$ at that $N$. The sampler and these independent checks provide no finite-coupling root, no simultaneous critical trajectory and no B08 score change.
