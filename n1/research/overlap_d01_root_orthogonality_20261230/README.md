# Root rotations of measured paths on the positive sea

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [Application](SeaRoots/Application.lean) · [Color reduction](SeaRoots/Color.lean) · [Replay](REPLAY.md)

Shaoyang Guo (`guoshaoyang-pku`) operated GPT-6.3 Astra for the formalization and checks on 30 December 2026. The source base is [2f9547d99](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/2f9547d99cefc3987e5c5a3b0fc4e190f476425c). This construction supplement formalizes the independent site rotation in [Paths §1](../mass_gap_d01_vanishing_sea_mass_20261229/paths.md) and connects it to the [two-row estimate](../overlap_d01_projected_sea_rows_20261230/README.md) for [Source §2](../mass_gap_d01_vanishing_sea_mass_20261229/source.md). Import `SeaRoots.Application`. The new declarations are in `XuGap.SeaRoots`.

## Result on the original fields

Fix a [residual stage](../mass_gap_u1_post_map140_actual_sources_20261229/XuGap/ActualU1ResidualStageDec30.lean) with $\rho>0$. Use the ordered slots, the four antiperiodic seams, the product link law and the gauge density $G$ from [the finite model](../mass_gap_u01_finite_input_20261228/ActualFiniteSU2OverlapU01.lean). Write $C$ for charge, $p_m$ for the vacuum, $K=D_m^{-1}(1-D)$ for `center` and $F_U(u,v)$ for the original two-field word, including its vacuum factor. All integrals below have the same $Z=\int Gp_m\,dU$. For continuous rows $f,w$ of the same gauge field, set

$$
 M(f,w)=\frac1Z\int Gp_m\, fK\overline w^{\,T}\,dU,\qquad
 P(f)=\operatorname{Re}M(f,f).
$$

[Signed](SeaRoots/Signed.lean) identifies $P$ with `SeaRows.budget` and proves the exact ordered identity

$$
 \frac1Z\int G F_U\big(f(1-D),C\overline w^{\,T}\big)\,dU=-M(f,w).
$$

The minus sign comes from field order. The right argument here is `partnerRow`. The [spin partner in the earlier chiral theorem](../overlap_d01_projected_sea_rows_20261230/SeaRows/Reading.lean) has its own chirality factor. This mixed formula allows arbitrary spin components.

A label $\ell=(x,a)$ consists of a site and one of its three open colors. An elementary row has the form
$$
 f_{\ell,p,i}(U)_{y,j,b}
 ={\bf1}_{y=\mathrm{end}(p)}{\bf1}_{j=i}\,
   \varepsilon(p)\operatorname{Ad}(U(p))_{ab}.
$$

Here $p$ starts at $x$. A `packet` is any finite complex linear combination of these rows at a fixed label. It may use several endpoints and spin components. [Walk](SeaRoots/Walk.lean) defines the identity path, elementary edges, inverses and concatenation. The seam factor $\varepsilon(p)$ multiplies the original `spinSeam` along the edges, with the same sign on reversal. [Rows](SeaRoots/Rows.lean) proves that one edge is literally the indicated row of `shift`.

For packets $f_\ell,w_{\ell'}$, [Cross](SeaRoots/Cross.lean) and [Split](SeaRoots/Split.lean) give
$$
 M(f_\ell,w_{\ell'})=0 \quad(\ell\ne\ell'),\qquad
 P\left(\sum_\ell z_\ell f_\ell\right)
 =\sum_\ell |z_\ell|^2 P(f_\ell).
$$

Aggregate repeated labels first. Within one label all interference terms remain. For a common site, keep the two packets' path, spin and coefficient lists fixed as their open colors vary. The lists on the two sides may differ. [Color](SeaRoots/Color.lean) gives
$$
 M(f_{x,a},w_{x,b})={\bf1}_{a=b} M(f_{x,0},w_{x,0}).
$$
In particular the **ordered field reading** on arbitrary color combinations is the reading at color zero times $\sum_a e_a\overline{d_a}$.

## Why the reduction survives the cutoff and the seam

1. For independent site frames $g$, change every link to $g_x U_{x,\mu} g_{x+\mu}^{-1}$. [Measure](SeaRoots/Measure.lean) proves preservation of the product Haar integral. [Collar](SeaRoots/Collar.lean) proves invariance of the actual gauge weight, including its convolution cutoff.
2. Let $T$ act by the adjoint frame at each row slot. [Site](SeaRoots/Site.lean) keeps the seam in the shift. [Automorphism](SeaRoots/Automorphism.lean) and [Wilson](SeaRoots/Wilson.lean) carry conjugation by $T$ through the polarity series and the massive Majorana matrix. This uses a continuous linear equivalence, so the rotation identity also respects the totalized sum outside its convergence set.
3. In the ordered matrix convention $(T^*)^T=T$. The fixed charge matrix has nonzero reference Pfaffian. Applying the Pfaffian congruence to that matrix gives $\det(T^*)=1$ in the actual ordered slots. [Orientation](SeaRoots/Orientation.lean) and [Law](SeaRoots/Law.lean) establish invariance of $p_m$ for every real $m$. The inverse comparison and the measured application use the positive sea only. At zero density [Weight](SeaRoots/Weight.lean) uses the vanishing weight and the bound $\|f\|\|w\|/m$ on its support to obtain continuity.
4. Internal site rotations cancel in $U(p)$. At the terminal slot the surviving endpoint frame cancels against the change of $K$. [Transport](SeaRoots/Transport.lean) and [Bundle](SeaRoots/Bundle.lean) leave only the initial color action. This remains true if one root lies inside the other path or if a path returns to its own root.
5. For two different labels, a half-turn at one site changes just one of their signs. For two colors at the same site take the axis of the color to be fixed. [Axes](SeaRoots/Axes.lean) and [Labels](SeaRoots/Labels.lean) realize these rotations by actual fundamental SU(2) matrices. The changed integral is its negative. For equality of the three diagonal entries, [Rotor](SeaRoots/Rotor.lean), [Cycle](SeaRoots/Cycle.lean) and [Invariant](SeaRoots/Invariant.lean) apply a simultaneous cyclic rotation with entries in $\mathbb Q(i)$.

## Consequence and boundary

Write $V(f,g)$ for the normalized absolute sum over whole spectral heights in [Reading](../overlap_d01_projected_sea_rows_20261230/SeaRows/Reading.lean) and $S(g)$ for the sea average of the squared Euclidean row norm. [Application](SeaRoots/Application.lean) proves, for distinct labels and a continuous second row,
$$
 m V\left(\sum_\ell z_\ell f_\ell,g\right)^2
 \le \left(\sum_\ell |z_\ell|^2 P(f_\ell)\right) S(g).
$$
If $\|g(U)\|\le H$ on the active set, `measured` gives the upper bound $H\sqrt{\sum_\ell |z_\ell|^2 P(f_{x_\ell,0})/m}$ for $V$ with the individual lists unchanged. The signed price is split before bounding the absolute height sum. There is no assertion that a general observable inserted into the signed integral preserves the cancellation.

The remaining analytic work in [Paths](../mass_gap_d01_vanishing_sea_mass_20261229/paths.md) includes bounding each common-root term using the two-site and selected-link estimates, counting the physical weights and deriving the uniform $a^{4/5}$ bound. This package does not assume that bound. It proves a finite-cutoff reduction and leaves the other retained variables, matching and the continuum realization separate. No score or milestone changes.
