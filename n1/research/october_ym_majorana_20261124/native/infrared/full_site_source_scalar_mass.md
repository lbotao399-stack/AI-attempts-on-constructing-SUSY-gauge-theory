# Comparing all physical site sources to the genuine scalar gluino mass

Let $D=\not D$ be the original unshifted adjoint operator in fine units, $B$ its actual covariant full site average, $P=B^\dagger B$ and $V=N^4$. For either native gauge action, every admissible field and $0<m\le1$,

$$
 \left|\log\frac{\mathcal W(D+mP)}{\mathcal W(D+m)}\right|
                  \le C\,[1+ S_g+Vm^2].                              \tag{1}
$$

The numerator uses the massless local subtractions for a smoothing perturbation; the denominator uses the original scalar-mass subtractions. At $m=ta$, $a=\ell/N$, the numerator is exactly the complete positive Grassmann norm at strength $t$ of the $12V$ original physical site rows $\sqrt a B$, including all simultaneous degrees and saturations. [Complete source identity](../../../stage30_20261124/infrared/full_source_mass_envelope.md)

**The exact site spectrum.** The operators $L=D+2P$ and $D_{\rm site}=2-4BL^{-1}B^\dagger$ use the [original uniform lift gap](../../../../fermion_refinement.md). For a positive site mass coefficient $0<r\le1$,

$$
 \mathcal W(D+rP)=\mathcal W(L)
 \left|\det\!\left[\frac r2 I+\frac{2-r}{4}D_{\rm site}\right]\right|^{1/2}.
                                                                    \tag{2}
$$

Indeed $D+rP=L-(2-r)P$ and the relative determinant of a finite-rank smoothing perturbation is the finite determinant on the site space. Along positive coefficients the kernel is the common kernel of $D,B$, which is zero by the gapped lift; the adjoint kernel is zero by the same argument. This fixes the continuous positive orientation. Write $X=BL^{-1}B^\dagger$. From $L+L^\dagger=4P$ one has $X+X^\dagger=4X^\dagger X=4XX^\dagger$. Thus $D_{\rm site}$ is normal and $D_{\rm site}+D_{\rm site}^\dagger=D_{\rm site}^\dagger D_{\rm site}$. Each nonzero eigenvalue $d$ with singular value $s=|d|$ consequently has $\operatorname{Re}(1/d)=1/2$. The modulus squared of the relative factor in (2), compared to the corresponding nonzero factor at $r=0$, is

$$
 \left|1+r(d^{-1}-1/2)\right|^2=1+r^2(s^{-2}-1/4),\qquad 0<s\le2 .
$$

On the continuum kernel $K=\ker D$, $B$ has a fixed lower bound: $u=2L^{-1}B^\dagger Bu$ for $u\in K$. The [finite-source kernel formula](../../../stage30_20261124/infrared/full_source_mass_envelope.md) gives

$$
  \lim_{r\downarrow0}\frac{\mathcal W(D+rP)}{\mathcal W(D+r)}
       =\det\nolimits_{K}\big((B|_K)^\dagger B|_K\big)^{1/2}
       \quad\hbox{with log modulus bounded by } C\dim_\mathbb C K .
$$

This follows also by splitting off the finite kernel and expanding the perturbation in its Schur complement: the first term there is $rP|_K$ compressed to $K$, with $O_U(r^2)$ error at each fixed field. The complementary determinant has the same limit for both perturbations, since their zero-mass prescription is common. The identity removes the kernel mass powers before comparing nonzero factors.

**Comparing the ordered small singular values.** Write $\sigma_j$ for the increasing full singular values of $D$ and $s_j$ for those of $D_{\rm site}$, with kernel multiplicities. The exact identities are

$$
 D_{\rm site}B=2BL^{-1}D,\qquad
 D(2L^{-1}B^\dagger)=B^\dagger D_{\rm site},\qquad
 B(2L^{-1}B^\dagger)=I-D_{\rm site}/2 .
$$

On the continuum singular band through $b$ one has $(1-b\|L^{-1}\|)\|u\|\le2\|L^{-1}\|\|Bu\|$ by the lift identity. On the corresponding site band $\|(2L^{-1}B^\dagger)v\|\ge(1-b/2)\|v\|$ by the last identity and $\|B\|\le1$. The min–max principle applied to these images proves $s_j\le C\sigma_j$ whenever $\sigma_j$ is sufficiently small and $\sigma_j\le C s_j$ whenever $s_j$ is sufficiently small, with equal kernel dimensions. In particular, for any sufficiently small fixed upper threshold $b_0$, reduce it further so that $\sigma_j\le b\le b_0$ implies $s_j\le Cb\le1$ and both comparisons apply. All site indices beyond $n(b)=\#\{\sigma_j\le b\}$ have $s_j\ge cb$. The [unrestricted Weyl count](../../../../chiral_spectral_count.md) and min–max give for each operator, through any sufficiently small threshold $v$, at most $C(1+S_g+Vv^4)$ states. For $D$ the two chirality-specific estimates may be added.

For $0<\sigma_j\le b$, the ratio of $s_j^{-2}-1/4$ to $\sigma_j^{-2}$ lies between fixed positive constants. Therefore the logs of $1+m^2(s_j^{-2}-1/4)$ and $1+m^2/\sigma_j^2$ differ by at most a constant per such mode, uniformly down to zero. The site modes above this group satisfy

$$
 \sum_{\substack{j>n(b)\\\text{site singular modes}}}
        \log[1+m^2(s_j^{-2}-1/4)]\le C m^2[V+(1+S_g)b^{-2}] .
$$

For $cb\le s_j\le b_0$ integrate the preceding count against $2v^{-3}$ up to $b_0$, and use the total site dimension $12V$ at higher energies. For the scalar mass the [original squared-mass derivative](../../../../sector_mass_matching.md) gives the same absolute remainder bound after keeping the kernel mass power and all the positive terms $\tfrac14\log(1+m^2/\sigma_j^2)$ through $b$. In detail the subtracted short-time term costs $CVm^2$. The replacement of $e^{-(v+\sigma_j^2)}/(v+\sigma_j^2)$ by $1/(v+\sigma_j^2)$ for each retained mode costs at most $m^2$ after integration in $v\in[0,m^2]$. Above $b$ one uses the same integrated singular count up to $b_0$ and the uniform time-one heat trace for higher energies. Zero-mode corrections after removing their exact mass powers obey the same short-time bound. Equation (2) supplies the site log products with the identical coefficient $1/4$. The original limiting kernel ratio costs at most $C n(b)$. Taking $b=b_0\sqrt m$ now gives $n(b)\le C(1+S_g+Vm^2)$ and the high cost at most $C(Vm^2+1+S_g)$. This proves (1), including fields on nonzero topological components.

**Actual all-site measure.** For $g_N^2=K/\log N$ and $Vg_N^2\ll Q_N\ll V$, the logarithmic comparison error in (1) is $O(V)=o(Q_N/g_N^2)$ on the whole hard domain. Thus the fully normalized $12V$-row positive source law for $\sqrt{m_N/t}\,B$ has the same unconditioned macroscopic signed Chern and shifted-energy profile rates as the genuine [scalar-mass law](all_mass_physical_source_profiles.md) for every $0<m_N\le1$. The comparison also holds in every common exact-charge sector before and after its own normalization. At $m_N=ta$ the rate is $\mu(T^4)+2K\|\nu\|_{\rm TV}$ on $\mu\ge8\pi^2|\nu|$. In particular a fixed nonzero signed profile with its minimal energy has finite cost under the complete set of local physical site sources. A fixed number of strictly massless rows has infinite cost for that same profile at this speed by the [finite-row boundary-index estimate](massless_finite_source_macroscopic_profile.md). The distinction concerns the number of physical rows retained in the complete source norm.

Finally, when $m_N\to0$, the site-source and genuine scalar-mass laws also share all speed-$V$ large-deviation bounds for the normalized original action profile. On $S_g/V\le \beta^{-1/2}$ the log comparison is $o(V)$ uniformly by (1). Outside this set both original Boltzmann integrals are negligible on speed $V$, even after division by their full normalizations, by the crude heat upper $e^{CV}$ (or (1)), the gauge action exponent and the true massless lower $\exp[-C V(1+\log\beta)]$. For the massive denominator the latter follows also from the original squared-mass derivative on charge zero. The site rows here obey $\log\det(I+m_NBB^\dagger)\le12m_NV=o(V)$. Consequently the [spatial action rate](native_massless_spatial_action_pressure.md) applies to the genuine scalar mass throughout this vanishing-mass interval, with the same natural gauge fluctuation scale and its full native scalar-filter term.
