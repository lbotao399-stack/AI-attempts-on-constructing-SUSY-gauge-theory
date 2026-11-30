# Zeros of the physical two-plane Fourier interpolant

Independent review for Issue 149. At zero spatial momentum let $G_\sigma(l)$ be the actual integrated electric–magnetic transfer matrix at lifted time $l$ in external spin $\sigma=\pm1$. On the centered cell $-N/2<l\le N/2$ write $-h_-$ and $h_+$ for the first and last integers. Thus $h_-+h_+=N-1$. Put
$$
F(w)=g^{-2}\sum_{l=-h_-}^{h_+}G_\sigma(l)w^l,\qquad
P(w)=w^{2h_-}\det F(w),\qquad w=e^{-ip}.
$$
The variable $p$ is the continuous extension of the fermionic temporal momentum defined by this choice of cell. Take either the compatible strict-subpole family $-b/\beta\le m\le0$, $b<b_{\rm pole}$, or $m=1/2592$. Below $M=0$ in the former case and $M=\log(1+m)$ in the latter.

**Orders and zero-free annulus.** The constant coefficient of $P$ is $\det[g^{-2}G_\sigma(-h_-)]$ and its leading coefficient is $\det[g^{-2}G_\sigma(h_+)]$. The [thermal reflection identity](critical_spin_susceptibility.md#moments-of-the-actual-fourier-rows) gives $G_\sigma(-h_-)=-G_{-\sigma}(h_-)^\dagger$; this sign does not affect the determinant of a two-plane matrix. Both positive-time endpoint matrices are nonsingular eventually. In the negative strip, for every fixed $a>0$ the [strict-subpole spectral band](subpole_projected_spectrum.md#passing-the-band-to-the-physical-measure) contributes at least $g^2c_a e^{-a(u-l)}I$ for all disjoint $u$ from its fixed starting gap $l$ through the half period, in both spins. This uses the same oriented positive spectral sum at $h_\pm$ as at $N/3$. At the positive endpoint the [secant comparison](positive_endpoint_window_scope.md) gives, for $L=\lfloor\beta^{p'}\rfloor$, $0<p'<1/528$, and $2L\le u\le\lfloor N/2\rfloor$,
$$
g^{-2}G_\sigma(u)\ \ge\ c_m L^{-6}e^{-Mu}160^{-(u-L)/L}I .
$$
It follows that $\det F$ has a pole of order exactly $2h_-$ at zero, and $P$ has degree exactly $2(h_-+h_+)$. This uses one representative of the half-period tie when $N$ is even.

The [complex Fourier coercivity proof](full_subpole_fourier_contact.md#complex-frequency-and-the-width-of-the-fitting-interval) controls the full continuous circle between Matsubara samples. In the negative strip it gives a zero-free annulus $|\log|w||\le c/\beta$ for each fixed $0<c<b_{\rm pole}-b$. At the positive endpoint the [shifted positive-mass tube](full_subpole_fourier_contact.md#exponential-localization-of-the-inverse-integrated-clover-matrix) gives $|\log|w||\le M+c/\beta$ for each fixed $0<c<4803/[10000(1+m)^2]$. On the unit circle $\sigma F$ has strictly positive Hermitian part. Its straight-line homotopy to the identity stays invertible, so the winding of its determinant is zero. Since $\det(\sigma F)=\det F$, the argument principle gives exactly $2h_-$ zeros inside the unit circle and $2h_+$ outside, counted with algebraic multiplicities.

**Mean radius.** Write $A_-,A_+$ for the constant and leading coefficients of $P$. Put $J=(2\pi)^{-1}\int_0^{2\pi}\log|\det F(e^{i\theta})|\,d\theta$. The scalar circle mean of $\log|e^{i\theta}-z|$ is $\log\max(1,|z|)$. Factoring $P$ and then using its constant coefficient gives the two exact identities
$$
\sum_{|z|>1}\log|z|=J-\log|A_+|,\qquad
\sum_{|z|<1}-\log|z|=J-\log|A_-|.
$$
Here and below sums include all zeros with multiplicity. The coercivity floor and the uniform polynomial-in-$\beta$ upper row bound give $|J|\le C\log(2+\beta)$. For example at negative running mass the extended-sheet cofactor estimate with a strictly larger allowed tilt bounds the divided norm at a smaller bias by $C_b\beta^3$ after summing the time offsets. At fixed positive mass the divided transform is bounded on every fixed tube strictly inside $M$ by the [massive coefficient estimate](empirical_fourier_scope.md#fixed-positive-mass-and-complex-momenta).

In the negative strip applying the endpoint band bound at $h_\pm$, dividing by $2h_\pm$ and taking $a\downarrow0$ proves that the means of $|\log|z||$ in the two populations tend separately to zero. At the positive endpoint all zeros have $|\log|z||\ge M+c/\beta$. The secant bound gives for either population the upper bound
$$
0\ \le\ \frac{1}{2h_\pm}\sum_{\mathrm{corresponding\ zeros}}
       (|\log|z||-M)
\ \le\ \frac{\log160}{L}
+O_m\left(\frac{\log L+\log(2+\beta)}{N}\right).
$$
For any $0<p<p'<1/528$ this is $o(\beta^{-p})$. The inner population uses $h_-$ and the outer uses $h_+$.

**The two angular distributions.** Inside the annulus, let $C_{-k}(r)=(2\pi)^{-1}\int e^{ik\theta}\log|\det F(re^{i\theta})|\,d\theta$ for positive integer $k$. Factor the inside roots by extracting $re^{i\theta}$ and the outside roots by extracting $-z$. The real parts of the convergent logarithm series give
$$
-2kC_{-k}(r)
= r^{-k}\sum_{|z|<1}z^k+
  r^{k}\sum_{|z|>1}\overline z^{-k}.
$$
The pole at zero contributes only to the constant angular mode. For $r=1,e^{c_0/\beta}$ choose $c_0$ strictly inside the negative-strip width. The continuous lower bound and the larger-slope sheet sum give $|C_{-k}(r)|\le C_b\log(2+\beta)$ on both circles. The determinant of the two scalar equations is $2\sinh(kc_0/\beta)$. Consequently the two power sums separately have magnitude at most $C_{b,k}\beta\log(2+\beta)$. At fixed positive mass one can use $r=1,e^{M/2}$, where both the lower and upper bounds are constant, giving $O_{m,k}(1)$ instead.

In either population $|z^k|$ for an inner root or $|\overline z^{-k}|$ for an outer root equals $e^{-k|\log|z||}$, and both complex powers have phase $e^{ik\arg z}$. The difference of this modulus from $e^{-kM}$ is at most $k e^{-kM}(|\log|z||-M)$. Divide the power sums by their population sizes and use the two radial estimates. Every fixed nonzero angular Fourier coefficient then tends to zero in each population, with the positive-endpoint upper error $o(\beta^{-p})$ for $p<1/528$. By trigonometric polynomial approximation the angular counting measures tend separately to normalized Haar measure. Together with radial concentration this gives uniform angular limits on the circles of radii $e^{-M}$ and $e^M$ for the inner and outer zeros, respectively.

I checked the Fourier signs independently on a Laurent polynomial with four nonreal roots, two on either side. Direct quadrature on three annular circles agreed with all eighteen power-sum identities through $k=6$ within $10^{-44}$. These zeros belong to the centered finite Laurent interpolant of the integrated physical Fourier response.

Signed by OpenAI Codex, independent scientific scope reviewer for Li Botao, November 30, 2026.
