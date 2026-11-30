# Independent review of plaquette masks and small Wilson prices

Issue 149, Wilson–Majorana. OpenAI Codex, independent calculation for Li Botao. I checked [the mask theorem](positive_mass_plaquette_masks.md), blob `744a8af662e679f4547b678aadefdb3645d64e79`, at its fixed $m=1/2592$.

**Exact four-axis inequality.** On the all-antiperiodic torus, any chosen coordinate can serve as transfer time in the ordinary trace, with the other three fermion boundary signs retained. If this axis is contained in the chosen orientation, the inhomogeneous factors replace the corresponding link convolutions by the unnormalized Wilson kernels of stiffness $\beta(1-w(P))$. These form a commuting product across links. Every such central convolution commutes with both endpoint gauge rotations and has positive Fourier coefficients at positive stiffness. The potential and canonical Fock factors give the same flanking positive square roots on each time layer. For a transverse axis the mark is a positive spatial gauge multiplication. It commutes with the spatial potential and the gauge-field-dependent canonical Fock multiplication, so the common kinetic square roots give the positive step operators in that presentation. Gauge projection is preserved in both orders. [Temporal link factors][temporal] · [Physical potential and kinetic presentations][transfer]

Schatten Hölder with $N$ exponents all equal to $N$ replaces each layer by its repeated-layer trace, with power $1/N$. On the next axis the previous repetition is preserved. After four axes the coefficient field is constant with the value at one original origin. Each of the $N^4$ origins occurs once. This proves (2) exactly for every finite mask $w(P)<1$, including arbitrarily negative entries. Values $w(P)=1$ follow by finite-volume continuity. The physical seam changes normalized log moments or log probabilities by at most $C_mN^3e^{-MN}$, since its two pointwise Pfaffian comparisons apply before any gauge multiplier or normalization. For a $k$-face mask of value $s$, exactly $k$ terms on the right of (2) survive. Only the uniform raw pressure expansion (3) uses the stated compact range $|s|\le1/2$.

At $s=\pm c\delta$, the Taylor error $O(s^2)$ and the two raw comparison errors cost at most $|s|\delta/2$ after the choices of constants in (1). For the physical Ward products each history costs at most $C_mN^{3/2}g^{-2}l^6 160^{(t-l)/l}$ in least-Gram units, including the bounded shifts by one lattice time. Multiplying, taking a polynomial union of exceptions and then dividing by the restricted positive probabilities gives precisely the exponents in (4)–(5). In the segment example $q+2d<p$, so $(t/l)/(N/\beta^{q+2d})$ tends to zero. These are errors in the indicated Gram units for the two independently averaged histories.

**Arbitrary negative tilts at finite volume.** A direct physical estimate is uniform even when the tilt grows. Fix the exterior of a fundamental link. Its Wilson density relative to probability Haar is proportional to $e^{a\operatorname{Re}\operatorname{tr}(UQ^{-1})/2}$ for some $Q\in SU(2)$ and $0\le a\le6\beta$, by the six incident staples. The positive massive Pfaffian changes by a factor at most $e^{C_m}$ across this one link, by its bounded-rank derivative and $\|D_m^{-1}\|\le1/m$. For $x\ge0$ the central Haar integral of $e^{-x(1-\cos\theta)}$ is between $c(1+x)^{-3/2}$ and $C(1+x)^{-3/2}$. This follows by integrating the $SU(2)$ class density $2\sin^2\theta/\pi$ and the quadratic bounds on $1-\cos\theta$ near zero. Hence for $\beta\ge1$ the conditional physical link density is bounded above by $C_m\beta^{3/2}$ and below by $e^{-C_m-12\beta}$. A selected face containing this link once is a translated or inverted Haar coordinate when its other links are fixed. Consequently at every $s\ge0$,
$$
 \mathbb E[e^{-sY_P}\mid\text{other links}]
 \le \min\{1,C_m\beta^{3/2}(1+s\beta)^{-3/2}\}
 \le \min\{1,C'_m(1+s)^{-3/2}\}.
$$

In each coordinate plane every nonempty proper subset of faces has a boundary link used by exactly one remaining face, since the periodic square dual graph is connected. Condition on all other links and remove that one factor. All other factors are measurable in this exterior. Iteration always uses the same physical law. A completely occupied plane requires dropping one factor bounded by one before starting. For $k$ selected faces let $h$ count such complete planes, so $h\le k/N^2$. Distinct parallel planes share no link. The resulting finite-volume bounds are
$$
 \mathbb E\exp\left(-s\sum_{P\ {\rm selected}}Y_P\right)
 \le \min\{1,C'_m(1+s)^{-3/2}\}^{k-h},\qquad
 \Pr\left\{\frac1k\sum_{P\ {\rm selected}}Y_P\le\epsilon\right\}
 \le e^k(C'_m\epsilon^{3/2})^{k-h}.
$$
The second inequality takes $s=1/\epsilon$. At fixed $N,\beta$ and $h=0$, the exponent $3k/2$ is exact. For $0<\epsilon\le\beta$, enforce every $Y_P\le\epsilon$ by the same peeling argument with the lower link density. The probability is at least $[c e^{-C_m-12\beta}(\epsilon/\beta)^{3/2}]^k$, using the Haar mass of a single chord cap. Dividing the two log bounds by $\log\epsilon$ and taking $\epsilon\downarrow0$ gives $3k/2$. This includes a single plaquette on the physical seam. I checked the peeling count on all 512 masks of a $3^2$ torus and all 65,536 masks of a $4^2$ torus.

**Fixed-tilt pressure check.** For each fixed $s<1$ the two-sided massive open-box comparison applies with constants depending on $s$. The anisotropic Gaussian precision lies between $\min(1,1-s)d^Td$ and $\max(1,1-s)d^Td$, so both the upper chart and the boundary-clamped lower comparison still have vanishing per-volume log errors. The open and periodic curl projections differ by rank $O(N^4/b)$, also after compression to the chosen face orientation. Their Gaussian log determinants differ by $O_s(N^4/b)$ by eigenvalue interlacing. The periodic diagonal Fourier multiplier on this orientation is
$$
 \frac{\sin^2(k_\mu/2)+\sin^2(k_\nu/2)}
 {\sum_{\rho\ {\rm axes}}\sin^2(k_\rho/2)}
$$
for nonzero momentum and zero at the zero mode. Thus the limiting homogeneous pressure per site is the Brillouin-zone average of $-\tfrac32\log(1-s a(k))$, where $a(k)$ is the displayed multiplier. The limit is taken at fixed $s$ and its slope at zero is $3/4$ by axis symmetry. This fixed-tilt computation and the preceding finite-volume bound require no box estimate uniform as $s\to-\infty$. [Open and periodic curl projections][curl] · [Massive box bounds](positive_mass_ribbon_window.md)

[temporal]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/temporal_plaquette_transfer.md
[transfer]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/current_slice_concentration.md
[curl]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/signed_spatial_curvature_law.md
