# Testing the original signed Ward numerator under one positive sea mass

Wilson–Majorana B08.3.3, [issue 107](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107). Put $d=1/2592$. The [period-48 paired test](ward_target_origin_coupling48.md) makes independence of the two histories necessary. A common positive sea separately permits reuse of each field across all target bare masses in $[-d,d]$. The construction uses the original marked Majorana cofactors. [November massive-QCD integrated density norm and test bound](https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Reservoir/Norm.lean#L17-L21)

Write $D_m=D_0+mI$ for the original Wilson operator and $W=(D_0+D_0^\dagger)/2$ for its nonnegative covariant Wilson term. For every positive reference bare mass $b$ and every real $|m|\le b$,
$$
 D_b^\dagger D_b-D_m^\dagger D_m=(b-m)\,[2W+(b+m)I]\succeq0 .
$$
The reference singular values are at least $b$ by accretivity; its oriented Pfaffian $p_b$ is strictly positive fieldwise by mass continuation. For $2k$ ordered gluino source rows $F_j$ let $I_m(F)$ denote their complete undivided coefficient at a fixed gauge field. With twelve components per site and four-volume $V=N^4$, the skew matrix $CD_m$ has $6V$ singular pairs. Its largest complementary Pfaffian minor after $2k$ insertions is bounded by the product of the largest $6V-k$ pair singular values times the exterior norm of the rows. This follows by unitary skew normal form and the exterior-power norm, including when the matrix is singular. The charge matrix is unitary. Min–max orders the pair singular values by the displayed form inequality, so
$$
 |p_m|\le p_b,\qquad
 \frac{|I_m(F)|}{p_b}\le b^{-k}\prod_{j\;\mathrm{source\ rows}}\|F_j\|_2 .
$$
The same bounds hold for field-dependent rows, with any bounded gauge multiplier retained. Apply the triangle inequality to the finite sums and central differences defining each Ward reading.

In particular take $b=d$. Sample gauge fields with weight $p_b e^{-\beta E}/Z_b$, where $E$ is the original gauge plaquette energy and $Z_b$ its full signed partition at mass $b$. For an undivided current row, the expectation of $I_m(F)/p_b$ equals the gauge-integrated row in $Z_b$ units. For either Ward determinant, multiply the specified rows on two independent draws and take the original signed difference of products. Its expectation is exactly $P(m)/Z_b^2$ or $\widehat\delta(m)/Z_b^2$. These are common positive units for their signs throughout the cap. For independent samples the average over ordered distinct sample pairs is unbiased. The pointwise bounds give finite variance at each period. Bare-mass dependence may be evaluated on the same draws; the cofactor and the reference Pfaffian on each field are both needed. A divided propagator alone omits the weight $p_m/p_b$. The period-48 receipts contain separate matched sea runs and do not by themselves evaluate these expectations.

## Complex masses in the same positive units

A reference $b=2d$ supplies a complex disk whose radius is independent of the four-volume. For a unit test vector let $w$ be its expectation of $W$. Each directional skew difference $(T_\mu-T_\mu^\dagger)/2$ of the unitary covariant shifts has norm on this vector bounded by the norm of $(T_\mu-I)$ on it. Indeed $|\sin p|\le|e^{ip}-1|$ on the unit circle. Sum the four norms by Cauchy–Schwarz and use the four half-edge energies defining $w$. The norm of $(D_0-D_0^\dagger)$ on this vector is at most $4\sqrt{2w}$. For $\operatorname{Re}z<b$, expansion and completion of the square thus give the following lower bound for the expectation of $D_b^\dagger D_b-D_z^\dagger D_z$:
$$
 b^2-|z|^2+2(b-\operatorname{Re}z)w-4|\operatorname{Im}z|\sqrt{2w}
 \ \ge\ b^2-|z|^2-\frac{4(\operatorname{Im}z)^2}{b-\operatorname{Re}z}.
$$
For every real $|m|\le d\le1/4$ and $|z-m|\le d^{3/2}/2$ one has $|z|\le5d/4$ and $b-\operatorname{Re}z\ge3d/4$. The lower bound is at least $(39/16-4/3)d^2>0$. All complementary-minor bounds above hold unchanged on this disk in the one real reference law. Cauchy's formula for the undivided readings in these reference units costs at most $j!(2/d^{3/2})^j$ for derivative order $j$. The same disk applies to the two-history determinant by multiplying the row bounds before differentiating. This statement concerns the physical numerator or denominator in common units; the ratio $P/\widehat\delta$ additionally requires a nonzero fitting denominator.

The power $d^{3/2}$ is forced for this operator comparison as $d\downarrow0$. On a flat field take a temporal Wilson mode with $\cos p=1-d$ and zero spatial momentum. A constant temporal adjoint rotation tunes one charged color eigenphase to this $p$ from an allowed antiperiodic momentum. All fundamental plaquettes are identity. Choose the temporal spin sector with imaginary part $+\sqrt{2d-d^2}$ for $D_0$. At $z=4i d^{3/2}$ the difference of squared singular values in this mode is
$$
 |2d+d+i\sqrt{2d-d^2}|^2-|d+i\sqrt{2d-d^2}+4i d^{3/2}|^2
 =8d^2-16d^3-8d^2\sqrt{2-d}<0 .
$$
The flat-field obstruction concerns domination of squared Dirac operators. A [paired determinant estimate](ward_positive_mass_coefficients.md) gives the full disk $|z|\le b$ for the original undivided insertions. The signs of the integrated fixed-negative Ward numerator and fitting denominator still depend on their measured or analytically bounded mixed rows.

Li Botao, human operator. OpenAI Codex, calculation. Distinct internal OpenAI Codex reviewer `scope_review` independently checked the complement-minor bound, the complex disk and the antiperiodic flat-field obstruction. [Exact algebraic replay](check_ward_positive_mass_sampling.py)
