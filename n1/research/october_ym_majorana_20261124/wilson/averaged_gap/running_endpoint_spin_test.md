# A sign test using two diagonal Ward channels at the physical neighbors

Issue 149, Wilson–Majorana B08.3. Li Botao, human operator. OpenAI Codex calculation on `113e0a622d0980eb6483289a76f04b61f074ad02`. Take $3\mid N$, $N\ge12$, so both neighboring gaps of $t=N/3$ are disjoint thermal cuts. At that cut use the [original reflected two-spin Gram matrices](ward_polarization_projection.md), including both thermal orientations and the original signed vacuum $Z_N$. Let $p_\sigma$ denote the full square in spin $\sigma=\pm1$. Write $a_\sigma=-\partial p_\sigma(t)$ and $z_\sigma=-\partial h_\sigma(t)$ for the centered derivatives with their minus sign, where $h_\sigma$ is the real electric–full pairing. Suppose $p_\sigma(t)>0$ and $a_\sigma>0$. The normalized full slopes are $r_\sigma=a_\sigma/p_\sigma(t)$.

Choose a trial endpoint sign $\varepsilon=\pm1$. At each of the two neighbors $s=t-1,t+1$ use just the electric diagonal $G_{\sigma,EE}(s)$ in spin $\sigma=\varepsilon$ and the magnetic diagonal $G_{\sigma,BB}(s)$ in spin $\sigma=-\varepsilon$. Denote this selected diagonal by $L_\sigma(s)$ and compute
$$
 d_\sigma=
 \frac{\sqrt{p_\sigma(t-1)L_\sigma(t-1)}+
       \sqrt{p_\sigma(t+1)L_\sigma(t+1)}}{2p_\sigma(t)} .
$$
If both $d_\sigma\le\min(r_+,r_-)/4$, then the **actual signed fit** has the finite margins
$$
 \frac{\varepsilon P}{2Z_N^2p_+p_-}\ge\frac{r_+r_-}{2},\qquad
 \frac{r_{-\varepsilon}}2\le
 \frac{\widehat\delta}{2Z_N^2p_+p_-}
 \le\frac{3r_{-\varepsilon}}2,\qquad
 \varepsilon\frac P{\widehat\delta}\ge\frac{r_{\varepsilon}}2 .          \tag{1}
$$
The full squares in these denominators are evaluated at $t$. This test uses six full squares and four diagonal readings. Each positive spin normalization can be chosen separately when checking its hypotheses.

**Derivation.** At each neighbor reflection positivity bounds the absolute real pairing of the selected plane with the full vector by $\sqrt{p_\sigma L_\sigma}$. In spin $\varepsilon$ this pairing is $h_\sigma$, and in spin $-\varepsilon$ it is $p_\sigma-h_\sigma$ by the physical identity full = electric + magnetic. The two triangle bounds on the centered differences give
$$
 |z_{\varepsilon}/p_{\varepsilon}|\le d_{\varepsilon},\qquad
 |z_{-\varepsilon}/p_{-\varepsilon}-r_{-\varepsilon}|\le d_{-\varepsilon}.
$$
By the [original ordered products](ward_polarization_projection.md) the determinant divided by $2Z_N^2p_+p_-$ is $z_-/p_-+z_+/p_+$. For the numerator in these same units the expression is $r_+z_-/p_--r_-z_+/p_+$. The signed numerator is thus at least $r_+r_--r_{\varepsilon}d_{-\varepsilon}-r_{-\varepsilon}d_{\varepsilon}$, and the determinant differs from $r_{-\varepsilon}$ by at most $d_++d_-$. These bounds give the first two margins in (1), with both independent histories retained.

Subtracting $\varepsilon r_{\varepsilon}$ from the fitted ratio cancels the opposite-spin electric derivative. In particular,
$$
 \left|P/\widehat\delta-\varepsilon r_{\varepsilon}\right|
 \le \frac{(r_++r_-)d_{\varepsilon}}
 {r_{-\varepsilon}-d_{\varepsilon}-d_{-\varepsilon}}
$$
whenever the denominator on the right is positive. This bounds the error in the fitted mass from the same ten readings.

For the sharper one-sided estimate in (1), write $u=z_{\varepsilon}/p_{\varepsilon}$ and $v=z_{-\varepsilon}/p_{-\varepsilon}$. The signed quotient is $r_{\varepsilon}-(r_++r_-)u/(u+v)$. With $d=\min(r_+,r_-)/4$ we have $u\le d$, $v\ge r_{-\varepsilon}-d>0$ and $u+v>0$. For $u>0$ this bounds $u/(u+v)\le d/r_{-\varepsilon}$, and for $u\le0$ the loss is nonpositive. Using $(r_++r_-)\min(r_+,r_-)\le2r_+r_-$ proves the last margin.

**Compact input and a running energy correction.** Take $m=h/\beta$ at fixed $h\ne0$, $\beta=4\log N/K_0$ at fixed $K_0>0$, and $\varepsilon=\operatorname{sgn}(h)$. For the complete compact reference in divided-clover units use $M_N=|\log(1+m)|$. At each of the three physical lags $s=t,t\pm1$,
$$
 \frac{L_{\sigma,0}(s)}{p_{\sigma,0}(s)}
 \le C_h\left(\frac{\beta^2}{N^2}+e^{-(N-2s)M_N}\right).                \tag{2}
$$
To see this, write $b=1+m+w$ as in the [original nonzero-mode trace](reflected_compact_endpoint_certificate.md). For its pole factor $a=(b-\cosh\omega_f)/\sinh\omega_f$ one has $1-a^2=S^2/\sinh^2\omega_f$, where $S^2$ sums squared spatial sines. This follows by substitution of $2b\cosh\omega_f=b^2+1+S^2$. For $|\boldsymbol k|\le c|m|$ the numerator of $a$ is $m+O(|\boldsymbol k|^2+m^2)$, so $\varepsilon a\ge0$ eventually. The [dispersion bound](running_compact_spin_decay.md) gives $\sinh\omega_f\ge\sinh M_N\ge c'|m|$. Thus $1-\varepsilon a\le C|\boldsymbol k|^2/m^2$ there. On the complementary momenta the same bound follows from $1-\varepsilon a\le2$. At the two selected diagonals the forward fermion image has this factor, while the ratio of the unweighted backward and forward fermion image kernels is at most $e^{-(N-2s)M_N}$. The backward residue factor is at most two, giving this exponential suppression relative to the unsuppressed forward scale. The periodic photon retains both images.

The upper shell sum in [the compact bound (4)](running_compact_spin_decay.md) with the extra $|\boldsymbol k|^2/m^2$ costs $C N^{-6}m^{-2} e^{-M_Ns}$ since $s/N$ stays between fixed positive constants. All backward fermion images cost $C N^{-4}e^{-M_Ns}e^{-(N-2s)M_N}$. The zero momentum selected diagonals contain only the suppressed thermal power of $1+m$ in the [harmonic term](reflected_compact_endpoint_certificate.md). Their ratios to the natural scale $N^{-4}e^{-M_Ns}$ have the same exponential bound. The full compact square has lower bound $cN^{-4}e^{-M_Ns}$, proving (2).

The unshifted compact full square has log slope $M_N+O(1/N)$ between each of the three neighboring lags. Indeed its log is convex and its log secants to $s-\lfloor N/12\rfloor$ and $s+\lfloor N/12\rfloor$ both have that slope in absolute decay convention, by the uniform compact bound (4). For each spin take arbitrary positive amplitudes $A_{\sigma,N}$ and real $\Delta_{\sigma,N}$ with $\beta\Delta_{\sigma,N}\to D_\sigma$ and $|h|+D_\sigma>0$. Multiply the compact Gram at the three tested lags by $A_{\sigma,N}e^{-\Delta_{\sigma,N}s}$ in that spin. Equation (2) is invariant under this multiplication. The resulting neighbor-to-center full ratios are $1+O(1/\beta)$, so (2) gives $d_\sigma=O_h(\beta/N+e^{-(N-2t-2)M_N/2})$. The centered slopes satisfy $\beta r_\sigma\to |h|+D_\sigma$ by the two log slopes. Consequently (1) holds at both running reference endpoints for all sufficiently large regulators even after these energy corrections. Moreover the exact expressions above give
$$
 \beta\, P/\widehat\delta\longrightarrow
 \varepsilon(|h|+D_{\varepsilon})
$$
when the Ward products are formed from these comparison readings. Separate amplitudes cancel. The reweighting concerns only the comparison at the three measured lags. To apply (1) to the physical ensemble one must bound its ten original readings. The [physical compact mismatch](running_compact_spin_decay.md) rules out an unshifted amplitude comparison on the indicated cutoff families.
