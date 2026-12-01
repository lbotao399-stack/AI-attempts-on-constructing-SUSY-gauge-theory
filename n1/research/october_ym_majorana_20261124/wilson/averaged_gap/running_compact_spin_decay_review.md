# Independent check of physical and compact spin-square decay

Issue 149. OpenAI Codex reviewed the [running comparison](running_compact_spin_decay.md) for Li Botao at input `113e0a622d0980eb6483289a76f04b61f074ad02`. Both temporal spins use the full electric-plus-magnetic source with the original thermal sign.

**Mass-uniform Fourier bound.** For $w_i=1-\cos k_i$, $w=\sum_{i\;\mathrm{spatial\ axes}}w_i$, $b=1+m+w$ and $M=|\log(1+m)|$, the [original dispersion and full image weights][fourier] give
$$
 2b(\cosh\omega_f-\cosh M)
 =\left(2+2m-\frac{m^2}{1+m}\right)w+2\sum_{i<j\;\mathrm{spatial\ axes}}w_iw_j,
 \qquad w/15\le\cosh\omega_f-\cosh M\le5w .
$$
The constants use $|m|\le1/2592$, $w\le6$, and $1<2+2m-m^2/(1+m)<3$. Hence $\sinh\omega_f\ge\sqrt{2w/15}$ and $\omega_f\le M+\sqrt{10w}$. These bounds include $m=0$. In the [two spin traces](reflected_compact_endpoint_certificate.md), $E(x-\sigma az)+B(x+\sigma az)+2Bry\ge2Bx$ for $s\le N/2$. On the cube of labels in $[\lceil N/s\rceil,2\lceil N/s\rceil)$ along each axis, $B\ge c|\boldsymbol k|^2$ and $s|\boldsymbol k|$ is bounded above and away from zero for large $s$. The forward images give $cN^{-3}|\boldsymbol k|e^{-Ms}$ per mode and there are at least $(N/s)^3$ modes. The upper shell sum costs $CN^{-4}(N/s)^4e^{-Ms}$. The harmonic term is nonnegative and bounded by $CN^{-4}e^{-Ms}$ using both weights in equation (13) of the Fourier formula. This proves (4) uniformly through zero mass.

**Gaps and periods.** For each fixed $\epsilon>0$, the [two-shell spectral estimate][band] at a fixed disjoint gap $l$ gives $p_\sigma(s)\ge c_\epsilon g^2e^{-\epsilon(s-l)}$ for $s\ge l$. The [four-axis theorem][stars] extends the required fixed-gap convergence and band estimate to every $3\mid N$ in its own mass interval. For $s\le AN/\beta$ the scaled logarithmic lower bound is at least $-A\epsilon$ in the limit. Taking $\epsilon\downarrow0$ afterwards proves the short anchor. The finitely many earlier separated gaps have positive massless full-square limits in $g^2$ units. At $t=N/3$ the cofactor bound gives $\limsup(\beta/t)\log p_\sigma(t)\le-(u_0+h)$. The compact estimate yields $\lim(\beta/t)\log(g^2p_{\sigma,0}(t))=-|h|$. The ratio in (1) thus keeps both the original signed vacuum and the divided-clover normalization.

The positive transfer moment representation gives log convexity on gaps $3,\ldots,N-3$ and passes to the finite-period reference. Its physical forward secant from $s$ to $t$ gives (2). For $s/\beta\to\infty$ and $s=O(N/\beta)$, the compact decrement lies between the forward secant to $2s$ and the backward secant from $\lfloor s/2\rfloor$. By (4) both secants differ from $M$ by at most $C/s$. Consequently
$$
 \lim_{N\to\infty}\beta\log\frac{p_{\sigma,0}(s)}{p_{\sigma,0}(s+1)}=|h| .
$$
Subtracting this limit gives (3). Any violating gap between $s$ and $2s-1$ would be another admissible sequence, so the consecutive product bound follows. [Physical moment representation](ward_reflected_moment_bounds.md)

The [stronger negative-mass coefficient][subpole] uses congruent cubes of one integer side $L$ with $\sqrt\beta\le L\le2\sqrt\beta$, $N/L$ an even integer and $3\mid N$. At $h=-12/25$ its relative coefficient exceeds $16457112/10^7$. At this mass the all-period estimate alone gives $77/100-24/25=-19/100$. At $h=12/25$ the relative coefficient is $77/100$ on all admissible periods. The strict-subpole hypotheses include $h=0$ and exclude $h=-b_{\rm pole}$. The signed Ward fit still uses the mixed electric–full overlaps.

[fourier]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_physical/determinant/all_period_reference_determinant.md
[band]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/subpole_projected_spectrum.md
[stars]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/reweighted_angular_stars.md
[subpole]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/subpole_winding.md
