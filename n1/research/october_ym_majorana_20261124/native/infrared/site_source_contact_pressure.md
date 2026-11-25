# The unsubtracted site-source contact in the massless vacuum

For either native action use the original periodic massless vacuum probability $\mu_N$, $V=N^4$, spacing $a=\ell/N$, $3\mid N$ and $g^2=K/\log N$ with fixed $K,\ell>0$. Fix a smooth real scalar profile $0\le h\le1$ on the physical torus. At strength $t>0$ use all original site rows $\sqrt a\,\sqrt{h_a}B$, where $h_a$ is multiplication by the sampled profile and $B$ the original covariant average. Denote their complete positive partition by $Z_h(ta)$, and denote the original massless partition by $Z_0$. More generally $Z_h(m)$ uses $\sqrt{m/t}\,\sqrt{h_a}B$ at strength $t$. For every $m=m_N>0$ tending to zero,
$$
 \liminf_{N\to\infty}\frac{1}{Vm^2}\log\frac{Z_h(m)}{Z_0}
 \ \ge\ \frac{\ell^{-4}\int_{T^4} h(x)^2\,\mathrm d^4x}{4(2\pi)^4}
 \int_{[-\pi,\pi]^4}\operatorname{tr}_{\rm spin,color}
 \big[(D_0(k)^\dagger D_0(k))^{-1}-\mathbf1/4\big]\,\mathrm d^4k .
 \tag{1}
$$
Here $D_0(k)$ is the free one-cell Bloch matrix of the original site action. The coefficient is strictly positive for $h\ne0$. At $m=t\ell/N$ the scale in (1) is $t^2\ell^2N^2$. The [bulk pressure](native_massless_source_pressure.md) bounds the same log ratio by $o(N^4)$.

**Determinant on the vacuum support.** The site matrix $D$ is invertible $\mu_N$-almost surely. Its subtracted inverse $D^{-1}-\mathbf1/2=B\not D_f^{-1}B^\dagger$ is skew Hermitian. Put $A=\sqrt{h_a}(D^{-1}-\mathbf1/2)\sqrt{h_a}$. The compatible-source identity and the finite determinant lemma give at each such field
$$
 \log\frac{\mathcal W(\not D_f+m B^\dagger h_a B)}{\mathcal W(\not D_f)}
 =\tfrac12\log|\det(\mathbf1+m A)|
 =\tfrac14\operatorname{Tr}\log(\mathbf1+m^2 A^\dagger A).
$$
The positive source integral can also have weight off the vacuum support. Retaining its integral on that support and applying Jensen bounds $\log(Z_h(m)/Z_0)$ below by the expectation of the displayed log. Truncation from below by any bounded nonnegative variable dominated by that log suffices. [Compatible-source identity](../../../stage30_20261124/infrared/full_source_mass_envelope.md) · [Uniform-profile determinant](full_site_source_scalar_mass.md)

**Removing the unknown small singular values in the lower bound.** Let $H=\gamma_5D$ and use the even smooth cutoff $\chi$ in the [site contact estimate, §§1–2](../../../../site_mass_contact.md). Let $A_b$ insert $\chi(H/b)$ between $D^{-1}-\mathbf1/2$ and the right profile. Its operator norm is at most $b^{-1}$. Its difference from $A$ has rank at most the count $n(2b)$ of site singular values through $2b$. If singular values are ordered decreasingly, the rank perturbation inequality gives $s_j(A)\ge s_{j+n(2b)}(A_b)$ whenever this index exists. Since $\log(1+x)\ge x/(1+x)$ for $x\ge0$,
$$
 \frac{\operatorname{Tr}\log(\mathbf1+m^2 A^\dagger A)}{Vm^2}
 \ge \frac{\|A_b\|_{\rm HS}^2-n(2b)/b^2}{V(1+m^2/b^2)} .
$$
With $b=\max(\sqrt g,\sqrt m)$ one has $b\to0$, $g/b\to0$, $m/b\to0$, and
$$
 \frac{\mathbb E_{\mu_N} n(2b)}{Vb^2}
 \le C_K\big[(V^{-1}+g^2)/b^2+b^2\big]\longrightarrow0 .
$$
The cited Hilbert–Schmidt comparison gives a mean squared error $o(V)$ between $A_b$ in box tree frames and the corresponding flat constant-removed covariance with the same two profiles. Both free chiral blocks contribute equally. Section 2 evaluates its squared Hilbert–Schmidt norm divided by $V$ as the limit equal to four times the right side of (1). Cauchy–Schwarz gives convergence in mean of $\|A_b\|_{\rm HS}^2/V$ to this value. These estimates give (1). They also give the same lower coefficient in vacuum probability for the conditional log divided by $Vm^2$. The singular and low nonzero modes need no upper bound in either lower estimate.

The diverging source list contains up to $12V$ rows with the original physical normalization, including coincident sources. A fixed list of four smooth physical rows tests a different determinant.
