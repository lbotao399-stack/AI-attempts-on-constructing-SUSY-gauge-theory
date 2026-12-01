# A time-summed bound for the two suppressed spin projections

Issue 149, Wilson–Majorana B08.3.4. Li Botao, human operator. OpenAI Codex calculation on `b591a887ac5741c673c4fed0bc8a63ef9850f7c1`. Use the [original reflected electric and magnetic Gram matrices](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/positive_mass_spin_order.md) $G_\sigma(u)$ at separation $u$ and spin $\sigma=\pm1$. The bare mass is $m=1/2592$, $M=\log(1+m)$, $g^2=4/\beta=K/\log N$ at fixed $K>0$. The following is in the positive physical Wilson–Majorana vacuum with its own partition. For the electric diagonal in spin $+$ and magnetic diagonal in spin $-$ one has, for large $3\mid N$,
$$
 \sum_{\substack{3\le u\le \lfloor5N/12\rfloor\\\mathrm{time\ separations}}}
 e^{Mu}\bigl[G_{+,EE}(u)+G_{-,BB}(u)\bigr]\le C_m g^2 .                \tag{1}
$$
At $t=N/3$ and each of $t-1,t,t+1$ this gives
$$
 G_{+,EE}(u)+G_{-,BB}(u)\le C_m g^2 e^{-Mu}/N .                       \tag{2}
$$

**The tilted Wilson inverse on an entire time interval.** Use the unitary covariant shifts $T_\mu$ of the bare Wilson operator, incorporating its temporal spin seam. The temporal part of its hopping is $-P_-T_0-P_+T_0^*$ with $P_\pm=(1\pm\gamma_0)/2$. Let $f(s)$ be the periodic distance of time slice $s$ from zero. Put $d_s=f(s+1)-f(s)$ and $D'=e^{Mf}D_m e^{-Mf}$. The real part of the three spatial Wilson terms is the sum of the positive operators $1-(T_i+T_i^*)/2$; the spatial Dirac terms have zero real part. For $P_-$, the forward hopping across the bond from $s$ to $s+1$ is multiplied by $e^{-Md_s}$. The real part of its quadratic form is bounded below by minus that factor times the sum of the squared norms at the two ends divided by two. For $P_+$ the backward hop on the same bond gives $e^{Md_s}$ instead. Thus the diagonal lower coefficient on slice $s$ in spin $\sigma$ is
$$
 1+m-\tfrac12\bigl(e^{\sigma M d_s}+e^{\sigma M d_{s-1}}\bigr)\ge0.
$$
On the interval $J=\{1,\ldots,\lfloor N/2\rfloor-1\}$ both slopes are one. There the minus coefficient equals $e^M-e^{-M}=2\sinh M$. If $P$ projects onto the minus spin on $J$, then $\mathrm{Re}\,D'\ge 2\sinh(M) P$. The physical $D_m$ is invertible at positive mass. With $x=D'^{-1}Py$ this gives
$$
 2\sinh(M)\|Px\|^2\le \mathrm{Re}\langle x,Py\rangle
 \le\|Px\|\,\|Py\|,\qquad \|P D'^{-1}P\|\le (2\sinh M)^{-1}.           \tag{3}
$$
All these inequalities are fieldwise on the finite antiperiodic torus.

**The actual clover traces.** Use the projected source at zero spatial momentum, summing both ends with the common factor $N^{-3/2}$ at each end. Spatial translation invariance recovers the original fixed-source, summed-sink expectation. Magnetic blades commute with $\gamma_0$ and electric blades anticommute. Therefore both ends of the $(-,BB)$ and $(+,EE)$ contractions have gluino spin $-$. The barred blade contributes the original minus sign, equivalently the adjoint of the anti-Hermitian blade. With Hilbert-space source columns the reflected trace includes exactly the constant sign $\sigma$, positive for the electric choice here and negative for the magnetic one. [Worker sign and seam verification](positive_mass_signed_polarization_review.md) [Original source contraction](../ward_ensemble/ward_sample.py) · [Projected physical trace conventions](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/subpole_projected_spectrum.md)

Stack all such source vectors on $J$ into one source and do the same at the sink, keeping the finite external spin readouts. The expected squared Hilbert–Schmidt norm of either stack is at most $C_m |J|g^2$. Indeed the spatial sites are orthogonal before the inverse is inserted. The squared clover at each site is bounded by a constant times the sum of its original plaquette prices, whose expectations are at most $C_m/\beta$. The finite number of blades and their fixed spin matrices only change this constant. [Massive plaquette moments](positive_mass_plaquette_masks.md)

By (3) and Cauchy–Schwarz the absolute value of the integrated, stacked contraction is at most $C_m|J|g^2$. For a displacement $u=s'-s$ within $J$, the inverse supplies exactly the factor $e^{Mu}$. Gauge and time translations in the actual measure identify the forward readout at each such pair, including the original fermion seam when changing the time origin. At $u\ge3$ the result after the common reflected sign is the nonnegative diagonal $G_\sigma(u)$ by the original transfer Gram formula. For $u<3$, without any transfer interpretation, the ordinary inverse bound $\|D_m^{-1}\|\le1/m$ and the single-sheet source estimate bound the absolute unweighted contraction by $C_m g^2$. Summing $e^{Mu}$ over all $u<3$ thus costs at most a constant depending only on $m$ per initial slice. For either selected diagonal,
$$
 \sum_{\substack{3\le u<|J|\\\mathrm{time\ separations}}}
 (|J|-u)e^{Mu}G_\sigma(u)\le C_m |J|g^2 .
$$
For $u\le5N/12$ the multiplicity is at least $cN$, proving (1). Each diagonal is a positive sum of transfer exponentials on noncontact lags. Hence $e^{M(u-j)}G_\sigma(u-j)+e^{M(u+j)}G_\sigma(u+j)\ge2e^{Mu}G_\sigma(u)$ whenever both lags are in (1). Sum over $1\le j\le\lfloor N/24\rfloor$ to obtain (2).

**Consequence for the signs.** Let $p_\sigma$ be the full projected Gram in direction $(1,1)$, $d_\sigma=-\partial_0^c p_\sigma$, evaluated at $t$. The centered difference $-\partial_0^c G_\sigma(t)$ is a positive matrix for large $N$; indeed its quadratic form divided by the undifferentiated one tends to $\sinh M$ uniformly in unit source directions by the [physical spectral band and relative tail estimates](positive_mass_ribbon_window.md). Its $(+,EE)$ and $(-,BB)$ entries are at most $C_m g^2 e^{-Mt}/N$ by (2) at the two neighbors. In that positive matrix Cauchy–Schwarz gives
$$
 \left|\frac{-\partial_0^c(G_{+,EE}+\mathrm{Re}\,G_{+,EB})}{d_+}\right|
 \le\sqrt{\frac{C_m g^2e^{-Mt}}{Nd_+}},\qquad
 \left|\frac{-\partial_0^c(G_{-,BB}+\mathrm{Re}\,G_{-,EB})}{d_-}\right|
 \le\sqrt{\frac{C_m g^2e^{-Mt}}{Nd_-}}.
$$
If $N e^{Mt}\min_\sigma p_\sigma/g^2\to\infty$, these two signed ratios tend to zero. Substitution into the [original two-spin identities](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/positive_mass_spin_order.md) then gives $P/(2Z_N^2p_+p_-)\to\sinh^2 M$ and $\widehat\delta/(2Z_N^2p_+p_-)\to\sinh M$, where $Z_N$ is the physical partition. The required lower bound on the full current at this scale is open. Equations (1) and (2) are unconditional bounds on the signed physical Gram diagonals.
