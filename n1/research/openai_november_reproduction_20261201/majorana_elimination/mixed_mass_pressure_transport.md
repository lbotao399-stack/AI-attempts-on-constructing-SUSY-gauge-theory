# Transporting logarithmic mass insertions through zero on one gauge history

Li Botao, human operator. OpenAI Codex, Wilson–Majorana C14/C18 and B08, [Issue 107][issue], input [9a38586b][input]. Use the original thermal seam, $3\mid N$, $V=N^4$, $\beta=4\log N$ and $0<b<77/100$. The source and target masses $m,v$ are independently chosen in $[-b/\beta,\beta^{-1/60}]$ intersected with the bare cap. The November QCD [integrated bound][qcd] and chiral SU(5) [normalization of a test on its own density][su5] motivate comparing these two mass readings on one field.

Write $\mu$ for pure Wilson probability, $p_v$ for the oriented physical thermal Pfaffian and $H_{a_v}(v)$ for the product of its singular pairs clipped from below at $a_v=\max(c_b/\beta,v)$ as in [the common angular normalization][clip]. For a source use $\mu$, the probability $\nu_{{\rm abs},m}$ of density proportional to $|p_m|$ relative to $\mu$, or the analogous $\nu_{{\rm clip},m}$. Then
$$
 \frac{\beta}{V}\,\mathbb E_{\rm source}
         \log\frac{|p_v(U)|}{p_v(I)}
 = c(0)+O_b(\beta^{-1/120}).                                           \tag{1}
$$
The same estimate holds with target $H_{a_v}(v)$ and with the normalized original **signed** source at $m$. In particular (1) allows one mass to be zero and the other negative. The coefficient $c(0)\le-9/413$ is the [signed pressure coefficient][anchor].

## The target near a Pfaffian zero

Let the marked rectangles be the common angular Neumann boxes with lowest Wilson kinetic energy below $(77/100)/\beta$. Write $S$ for an exact set of such boxes and $v_S$ for their total number of sites. On the empty mark set $H_{a_v}(v)=p_v>0$ simultaneously for all target masses. For $0<z<1/4$ and each of the three positive sources,
$$
 \mathbb E_{\rm source}\!\left[
        \left(\frac{H_{a_v}(v)}{|p_v|}\right)^z-1\right]
       \le C_{b,z}e^{-c_{b,z}\beta^2}.                                 \tag{2}
$$
Each fixed target Pfaffian has a Haar-null zero set, since it is analytic and nonzero at identity links.

For a prescribed nonempty $S$, freeze all links except the [repair list][inverse] of $r\le C v_S/\beta$ internal spatial links. The prescribed pair of perpendicular color rotations in each smaller box forces its Neumann lower bound. The repair works for the source and target simultaneously, and leaves the other rectangles untouched. If a frozen box outside $S$ is marked the exact event is empty. Otherwise let $p_{{\rm ref},v}$ be the positive target Pfaffian on the repaired fiber. The target rank comparison and the inverse-moment estimate of [the repair proof, equations (2)–(3)][inverse] give, with normalized product Haar on the $r$ links,
$$
 H_{a_v}(v)\le(C_b\beta)^{Cr}p_{{\rm ref},v},\qquad
 \int |p_v|^{-z_0}\,dU_{\rm list}\le C_{z_0}^{r}p_{{\rm ref},v}^{-z_0}
 \quad (z<z_0<1/4).
$$
The first bound follows by singular-value interlacing for each changed link. The second uses the physical degree-two trigonometric Pfaffian on a link, translated to its target reference. The **source** clipped factor at $m$ has a supremum-to-infimum ratio at most $(C_b\beta)^{Cr}$ on this same fiber, by interlacing at its own floor. The Wilson conditional density relative to Haar is at most $(C\beta)^{Cr}$ by the product ball of radius $1/\beta$ around its maximum. Thus the conditional source density has this same form of bound for both $\mu$ and $\nu_{{\rm clip},m}$. Combining with the target estimates cancels $p_{{\rm ref},v}$ before the exterior integration. The moment of order $z_0$ on this exact set costs at most $\exp[C_{b,z_0}v_S\log(2+\beta)/\beta]$.

For the clipped source the exact-set probability is at most $C_b e^{-c_b v_S}$ by [the angular normalization][clip] and [the mark-set comparison][inverse]. For pure Wilson the [conditional angular forest estimate][angular] uses the same link conditional density with its fermionic forcing factor equal to one, hence zero logarithmic variation of that factor. Its conditional bound is uniform in the frozen exterior. Iterating it for the disjoint internal box variables bounds the probability that all prescribed boxes are marked by $e^{-c v_S}$. Hölder interpolation of the source probability with the preceding $z_0$ moment bounds the $z$ moment on each exact set by $C_b e^{-c_{b,z}v_S}$ for large $\beta$. Summing the nonempty sets costs
$$
 \prod_{B\,\mathrm{boxes}}(1+e^{-c_{b,z}|B|})-1
 \le C_{b,z}e^{-c'_{b,z}\beta^2},
$$
since $|B|\ge c\beta^2$ and there are at most $N^4=e^\beta$ boxes. Finally the absolute source density relative to its clipped source is bounded above by $Z_{{\rm clip},m}/Z_{{\rm abs},m}=1+O_b(e^{-c_b\beta^2})$. Apply this to the nonnegative excess in (2).

## The pressure insertion at fixed source mass

At target $u=\beta^{-1/60}$ the [simultaneous valence estimate][sim] gives (1) with error $O_b(\beta^{-1/60}\log^{14}\beta)$ relative to $c(u)$. The absolute and clipped sources have the same bound because their distance from the signed source in total variation is $O_b(e^{-c_b\beta^2})$ and the absolute value of the scaled, per-site anchor log is $O(\beta\log\beta)$. At any target $w\in[1/\beta,u]$ the matched parametrix in [the mass bridge, equations (2)–(5)][anchor] uses only the source face moments and like-plane covariance. These hold under $\mu$ and the original source at $m$ by [the oriented-face argument][sim]. They also hold under its absolute and clipped sources: each fixed face product is polynomially bounded in $\beta$, and the exponential normalization controls the change of its moment. In applying the strip proof all products inside one segment use at most $\lfloor\beta^{1/8}\rfloor$ elementary faces; the norm bound for the longest tree edge then follows by the chord triangle inequality. The accretivity and heat floor in this part are those of the **target** $D_w$. Therefore (5) of [the mass bridge][anchor] bounds the integrated derivative of the mixed log, still with the fixed source law, by $C_b\beta^{-1/120}$ in scaled per-site units.

Below $1/\beta$ take the mark-free event before varying $w$. Its restriction is independent of $w$. There $\operatorname{Re}D_w$ has the uniform angular heat floor and $H_{a_w}(w)=p_w$. The coincident two-sided estimate used in [the microscopic proof, equation (5)][sim] bounds the integrated absolute flat-subtracted local mass trace there by $C_b\beta^{-1/2}$ per site at each $w$ in the interval. For pure Wilson the same estimate on this event uses its pure face moments. The length is at most $(1+b)/\beta$. On the complement compare the two **endpoint** clipped logarithms directly: each flat-subtracted absolute log is at most $C V\log(2+\beta)$ there, since $a_w\ge c_b/\beta$ and the flat thermal pressure per site is bounded on the cap. The latter bound follows also at zero from the integrable free logarithm and its uniform thermal mesh estimate. The exceptional probability is $O_b(e^{-c_b\beta^2})$. This proves the assertion for the clipped target in all three probabilities. Jensen and (2) bound the absolute expected logarithmic clipping loss by $z^{-1}\log(1+C_{b,z}e^{-c_{b,z}\beta^2})$. For the signed source, its variation measure is $(Z_{{\rm abs},m}/Z_m)\nu_{{\rm abs},m}$. Apply the total-variation estimate to the bounded clipped log, then (2) to the nonnegative log loss to obtain the signed version of (1).

## Relative entropy and mass interpolation

For any two probabilities $P,Q$ chosen from pure Wilson, all these absolute seas and all these clipped seas,
$$
 0\le D(P\Vert Q)\le C_b V\beta^{-1-1/120}.                            \tag{3}
$$
Here $D(P\Vert Q)=\int \log(dP/dQ)\,dP$. In this identity each fermionic log weight relative to its flat Pfaffian has scaled expectation $c(0)+O_b(\beta^{-1/120})$ by (1). Its log partition relative to $p_m(I) Z_{\rm g}$ has the same expansion by [the signed pressure bound][anchor] and [clipping][clip]. The pure log density relative to itself is identically zero. Subtracting the two normalized log densities gives (3) in either direction, including when the mass interval crosses zero.

For $0\le t\le1$, Hölder and Jensen now give the interpolated normalization on a common field:
$$
 0\le-\log\!\int
    \left(\frac{dP}{d\mu}\right)^{1-t}
    \left(\frac{dQ}{d\mu}\right)^t d\mu
 \le \min\{t D(P\Vert Q),(1-t)D(Q\Vert P)\}.
$$
The comparison is at pressure scale $V/\beta$. A lower bound on the signed long-time Ward numerator relative to its denominator still requires the physical marked integrals.

## Source coefficients at a different valence mass

In the unit exterior-row norm the maximum of the vacuum-divided target cofactor, weighted by $a_v^j$ at source degree $2j$ and maximized also over $j$, is exactly $H_{a_v}(v)/|p_v|$ almost everywhere. This is the singular-pair maximization in [the common angular normalization][clip]. For **nonnegative** target $v$ and any of the three source probabilities, (2) strengthens to
$$
 \mathbb E_{\rm source}\left(\frac{H_{a_v}(v)}{p_v}\right)^{\kappa_b\beta^2}
 \le 1+C_b e^{-c_b\beta^2}.                                            \tag{4}
$$
If $v\ge c_b/\beta$ this ratio is one. Otherwise [the fieldwise count, equation (6)][inverse], using $\operatorname{Re}D_v=W+v$, bounds the number of target singular pairs below $y\le a_v$ by $Cv_S(y+N^{-2})^2$. Also $\sigma_{\min}(D_v)\le x$ implies $\lambda_{\min}(W)\le x$. The Haar estimate from the two spatial rotations in each $3^4$ box in [the same proof][inverse] bounds the latter event by $(C\sqrt{Vx})^{V/81}$ for $Vx$ sufficiently small. The pure law has density relative to Haar at most $e^{CV\log(2+\beta)}$ by its partition lower bound. The source clipped or absolute Pfaffian costs at most $9^{6V}$ in the numerator and has the original partition lower bound in that proof. Thus each source has the same Haar density bound. With $x_*=\beta^{-K}/V$ for a sufficiently large fixed $K$, the source probability of $\sigma_{\min}(D_v)\le r x_*$ is at most $e^{-c V\log(2+\beta)}r^{V/162}$ for $0<r\le1$.

Integrating the pair count against $dy/y$ gives
$$
 \log(H_{a_v}(v)/p_v)
   \le C v_S/\beta^2+C\log^+(x_*/\sigma_{\min}(D_v)).
$$
Indeed the count below $x_*$ is at most $C$ and the constant $N^{-4}$ in the squared heat bound above $x_*$ costs $C v_S N^{-4}\log(a_v/x_*)$. On the nonempty mark event the source has $\mathbb E[\mathbf1_{v_S>0}e^{c'v_S}]\le C_b e^{-c_b\beta^2}$ by the exact-set bounds above. The ultra-small tail gives $\mathbb E\max(1,x_*/\sigma_{\min})^{V/324}\le1+C e^{-cV\log(2+\beta)}$. Cauchy–Schwarz on this event proves (4) for sufficiently small $\kappa_b>0$. In particular the massless valence source maximum has a second moment even on the running negative sea, in absolute probability and hence against the variation of the signed measure.

For a **negative** target $v$ a transverse target zero with $p_m\ne0$ exists whenever $m\ne v$ in the cap and $3\mid N$, $N\ge36$, by [the two-mass crossing calculation](absolute_sea_mass_crossing.md). In a product coordinate chart there, take $x=p_v$. The Haar–Wilson Jacobian and $H_{a_v}$ are bounded below by positive constants on a smaller box. The pure and all clipped source densities are bounded below as well, as is the absolute source density for the indicated distinct $m$. The first absolute moment of the same maximum therefore dominates a positive multiple of $\int_0^\epsilon dx/x=\infty$ at each such cutoff. For the matched absolute source its second moment diverges by the same calculation, with one $|x|$ supplied by the sea weight. The logarithmic comparison (1) remains finite across these zeros.

Distinct internal OpenAI Codex AI reviewer `scope_review` checked the conditional repair with different masses, the pure box comparison, the fixed-source mass integration, the entropy identities and the nonnegative-target inverse moments. [Finite density checks](check_mixed_pressure_transport.py)

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/9a38586b5485d78a513a003b168ccd81ebd06979
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Reservoir/Norm.lean#L17-L21
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
[inverse]: angular_physical_inverse_moments.md
[angular]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/reweighted_angular_stars.md
[clip]: all_period_clipped_normalization.md
[sim]: simultaneous_pressure_curvature.md
[anchor]: running_signed_pressure_curvature.md
