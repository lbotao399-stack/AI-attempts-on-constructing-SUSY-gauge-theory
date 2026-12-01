# A spatial seam estimate from box-local mass lifts

Li Botao and OpenAI Codex, Wilson–Majorana B08/C14, PR #268. The [local source bound](buffered_averaged_reflection.md) requires comparisons between consecutive spatial spin partitions, with the original temporal antiperiodicity throughout. On a cubic fine lattice of side $N$, denote these by $Z_P,Z_A$, before and after switching one periodic spatial direction to antiperiodicity. The other two spatial boundaries may be fixed arbitrarily. For $0<a\le1/16$, $m\ge-a$ and $N\ge2\lceil a^{-1/2}\rceil$, the following bound holds for every Wilson coupling $\beta>0$:
$$
 0\le\log(Z_A/Z_P)
 \le 320 N^4 a^{5/2}
    +6N^3\log\frac{1+e^{-aN/32}}{1-e^{-aN/32}} .
 \tag{1}
$$
The adjustable $a$ is the mass scale used for the comparison. The physical mass and normalization on both sides are unchanged.

## Low spatial modes at the same spin cut

On each spatial slice use the same partition of the three circles into intervals of lengths between $r=\lceil a^{-1/2}\rceil$ and $2r$. Divide each circle into $\lfloor N/r\rfloor$ such intervals, distributing the residual sites. Choose the seam on a box boundary. Dropping every positive bond between boxes from the spatial Wilson kinetic form $W_{\rm sp}$ gives the direct sum $W_{\rm box}$ of covariant Neumann forms. Let $P$ project onto their spatial-color eigenmodes of energy at most $2a$ on each time slice and extend by the spin identity. It is real, measurable and gauge covariant. Its block matrices are identical for all twist phases at the chosen seam. This supplies the locality absent in the spatial spectral lift on the whole slice. [Earlier adaptive lift][lift] · [Earlier comparison of gapped spin sectors][gapped]

The scalar Neumann kinetic eigenvalues for an interval of length $s$ are $1-\cos(\pi j/s)\ge 2j^2/s^2$, $0\le j<s$. At heat time $1/(2a)$ its trace is bounded by
$$
 1+\int_0^\infty e^{-x^2/(a s^2)}\,dx
 =1+\tfrac12\sqrt\pi s\sqrt a < 2s\sqrt a.
$$
The three-dimensional scalar trace is a product of these factors. Its magnetic counterpart is at most three times the scalar trace: expand the Neumann hopping semigroup as a walk sum with the nonnegative scalar holding weights at boundary sites. Each closed color transport has trace of modulus at most three. Equivalently, add a constant times the identity to the negative kinetic matrix to make the scalar matrix entrywise nonnegative before expanding its exponential. The projection rank is at most $e$ times this magnetic trace. Summing box volumes gives
$$
 \operatorname{rank}_{\mathrm{color}} P\ \text{on each slice}
 \le 24 e\,N^3 a^{3/2}<72 N^3 a^{3/2}.
 \tag{2}
$$

Add $2aP$ to the Wilson matrix. At unitary seam phase $z$, the temporal and omitted spatial bonds are nonnegative in the kinetic form, and the box form exceeds $2a(I-P)$. The lifted matrix has Hermitian part at least $(m+2a)I\ge aI$. At $z=\pm1$ its oriented Pfaffian is real and strictly positive by the charge symmetry and continuation to large positive mass. [Physical charge orientation](coordinate_decimation.md)

## Positive trace comparison in the original time direction

In the canonical thermal slice replace $B_m\ge(1+m)I$ by $B_m+2aP_{\rm can}$, where $P_{\rm can}$ acts on the two coherent spin copies. The spatial pairing shear, positive gauge multiplier, electric convolution and Gauss projection are unchanged. The rank of the coherent update is twice (2). The positive matrix
$$
 B_m^{-1/2}(B_m+2aP_{\rm can})B_m^{-1/2}
$$
has eigenvalues in $[1,1+2a/(1+m)]$, and at most $2\operatorname{rank}_{\rm color}P$ exceed one. The coherent density on each occupation sector, before its common pair shear, is a fixed unitary conjugate of a complementary exterior power of $B_m^T$. Applying the same exterior power to the displayed congruence bounds every occupation sector between the original density and that density times $(1+2a/(1+m))^{2\operatorname{rank}_{\rm color}P}$. This does not require simultaneous diagonalization. Congruence by the remaining slice factors preserves the bounds. [Canonical slice and complementary powers][canonical]

The same box rule is used at every time, so each partition is the trace of the $N$th power of a single positive transfer. Its eigenvalues are ordered by min–max. For either real spatial spin choice $s$,
$$
 1\le Z_{\rm lift,s}/Z_s
 \le \exp\{320N^4a^{5/2}\}.
 \tag{3}
$$
Indeed $\log(1+2a/(1+m))\le2a/(1-a)$ and $288/(1-1/16)<320$. The lifted determinant never replaces the denominator of the physical source observable.

## Twist the boundary bond

At fixed fine links multiply the forward and backward hopping terms across the chosen seam by $z$ and $z^{-1}$, respectively. Only the determinant is used for a general complex twist. Each oriented seam block has rank at most $6N^3$, because the Wilson spin projector has rank two and the color dimension is three. Multilinearity in columns (or factorization of each rank update) gives a Laurent determinant with powers between $-6N^3$ and $6N^3$. Multiplication by $z^{6N^3}$ gives a polynomial with at most $12N^3$ zeros counted with multiplicity. The polynomial is nonzero at every unitary phase by accretivity.

Write $|z|=e^{Nu}$ and use diagonal scalar conjugation to distribute its modulus over the $N$ axial hops. The unitary phase remains on the seam. Relative to the unitary matrix at that phase, the axial Wilson term changes by at most $e^{|u|}-1$, using the orthogonality of the two directional spin projectors. Inside every spatial box the conjugating exponent varies by at most $2r|u|$. For an orthogonal projection restricted to that box, recenter the exponent by subtracting its midpoint. Integrating the commutator in the conjugation parameter bounds the change of the projection by $e^{2r|u|}-1$. Thus the total operator change is at most
$$
 (e^{|u|}-1)+2a(e^{2r|u|}-1)< a/2
 \qquad (|u|\le a/32).
$$
For example $r\le2a^{-1/2}$ and $e^v-1\le2v$ for $0\le v\le1/2$ give $(2+16\sqrt a)|u|\le6a/32$. All boxes use the same fixed cut, so the conjugation has no discontinuity inside a box. The unitary-twist inverse norm is at most $1/a$; the displayed perturbation proves that the closed annulus $e^{-Na/32}\le|z|\le e^{Na/32}$ contains no roots.

For each polynomial root $w$ outside this annulus, the absolute logarithmic contribution of $|1+w|/|1-w|$ is at most $\log[(1+e^{-Na/32})/(1-e^{-Na/32})]$. This follows by factoring out the larger modulus for an outer root and by the triangle inequalities for an inner root. The monomial factor has unit modulus at both endpoints. Taking half the determinant logarithm bounds the ratio of the two **lifted positive Pfaffians** field by field by the second term of (1). Integration preserves the bound. Combining it with (3) once, via $Z_A\le Z_{\rm lift,A}$ and $Z_{\rm lift,P}/Z_P\le\exp(320N^4a^{5/2})$, gives the upper bound (1). The lower bound is the [rotated parity trace](spatial_reflection_seam_test.md).

For sufficiently large $N$, taking $a=2048\log N/N$ yields an all-coupling upper bound $C N^{3/2}(\log N)^{5/2}$ for $m\ge-2048\log N/N$. At $m=-N^{-1/2}$ take $a=N^{-1/2}$ to obtain $C N^{11/4}$. For a fixed negative coefficient of $1/\log N$ the earlier $C N^3$ area estimate is stronger. The order-$N$ cost sufficient for the first spatial switch of a fixed-size physical local test remains open on the unrestricted Ward trajectory. [Earlier surface bound][area] · [Earlier all-coupling spin comparison][spin]

Independent internal AI reviews by OpenAI Codex checked the heat count, the noncommuting positive slice comparison, the complex twist annulus and the existing surface estimate. The [finite exact replay](check_box_lift_seam.py) exercises the noncommuting update, the nonlocal projection within a box and the reciprocal seam polynomial.

[lift]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f3ea3c1/n1/research/openai_november_reproduction_20261201/continuum/ADAPTIVE_SPATIAL_SPECTRAL_SIGN_LIFT.md
[gapped]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/critical_mass_gapped_comparison_seams.md
[canonical]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/intrinsic_covariance_20261125/local_mass_sources.md
[area]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/static_spatial_transfer.md
[spin]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/d2680ad5b7a341e5f1214da0a651d3a66cd220ab/n1/research/wilson_spin_winding/README.md
