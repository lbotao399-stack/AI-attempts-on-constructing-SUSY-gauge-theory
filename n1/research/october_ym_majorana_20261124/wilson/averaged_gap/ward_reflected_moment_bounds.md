# Two-sided physical Ward bounds from reflected short-gap moments

Issue 149, Wilson–Majorana B08.3. Li Botao and OpenAI Codex, input `0b84a51cded7633f96dae8437e5d6895cf2eefbd`. At the physical cut $t=N/3$, both Ward products admit rational enclosures from the electric, magnetic and full selfcorrelations at gaps $3$ through $3+d$ in the two temporal spins. With exact inputs the width between the two integrated polynomials is determined by a positive observable on those short gaps. The procedure keeps the original signed vacuum and both independent histories.

**Reflected data.** Use the [physical thermal representation, equations (1)–(3)][thermal] for the original Hermitian spin matrices $G_+,G_-$. In one of the three real source directions, write $X_\sigma(s)$ for its vacuum-normalized square. The directions are the electric clover, the magnetic clover and their original sum. With $x=e^{-E}>0$ for signed transition energy $E$, the positive transfer measure at gap three in the chosen direction gives
$$
 X_\sigma(3+j)=\int x^j\,d\nu_\sigma(x),\qquad
 X_\sigma(3+j)=X_{-\sigma}(N-3-j),\qquad 0\le j\le N-6 .
$$
The second equality uses the coherent spin adjunction on a real source. Thus an exponent $N-6-i$ costs only the opposite-spin reading at $3+i$. These identities are for the unrestricted integral. Bounds on omitted configurations in a restricted calculation must first be included in the short-gap intervals. Iterating the [October normalized gauge push](../../october/OctoberMarkedPushIntegral.lean) with terminal mark one preserves each input integral.

**Two sparse polynomials.** Fix $d$ distinct positive rational nodes; the nodes need no relation to the actual spectrum. Assume $1\le d<t-4$ and $N\ge36$ is divisible by three. For each $u=t-1,t,t+1$ put $k=u-3$, $H=N-6$. For $r=d-1,d$ form the polynomial $I_r$ with the following $2d$ possible exponents:
$$
 \{0,\ldots,2d-r-1\}\ \cup\ \{H-r+1,\ldots,H\}.
$$
The second set is empty for $r=0$. Match $x^k$ and its derivative at every node. The square rational system is invertible. Indeed a nonzero polynomial on these $2d$ powers has at most $2d-1$ positive roots counted with multiplicity by Descartes' rule, whereas homogeneous interpolation gives $2d$ roots. The target exponent lies strictly between the short and reflected powers when the reflected set is present, and exceeds every short power otherwise.

The difference $x^k-I_r(x)$ has $2d$ positive roots counted with multiplicity and at most $2d+1$ monomials. Descartes' rule forces all coefficients to be nonzero with strictly alternating signs in order of exponent. All prescribed roots are double and exhaust the positive roots. The coefficient at $k$ is one; precisely $r$ exponents exceed $k$. Thus throughout $x>0$,
$$
 (-1)^r[x^k-I_r(x)]\ge0 .
$$
Integrating the even-$r$ polynomial gives a lower bound for $X_\sigma(u)$, and integrating the odd-$r$ polynomial gives an upper bound. The same inequalities hold in quadratic-form order for the real part of the complete two-by-two spin matrix, with the reflected reading conjugated for the full complex matrix. All coefficients are rational. With interval inputs use the lower endpoint of the lower functional and the upper endpoint of the upper functional, respecting every coefficient sign.

**One short-gap width for all three physical lags.** The union of the two exponent sets has $2d+1$ elements. In its span there is exactly one polynomial $Q$ vanishing with its derivative at every node and having $Q(0)=1$. The double-root equations have rank $2d$ by the preceding invertibility. Every nonzero null vector uses all $2d+1$ coefficients by Descartes' rule, including its constant coefficient. It has no further positive roots and has constant sign on the positive axis, so $Q\ge0$. For each target $k$ the upper minus lower polynomial is a positive multiple of $Q$. Indeed, the coefficient of the power present only in the upper or only in the lower interpolant is nonzero. The multiplier equals their difference at zero. Consequently the distance between the two integrated polynomials, with exact data, at every one of the three lags is
$$
 [I_{\rm upper}(0)-I_{\rm lower}(0)]\int Q(x)\,d\nu_\sigma(x).
$$
The integral on the right is a linear combination of the original short spin squares. It vanishes precisely when that projected measure is supported on the chosen nodes (also for a zero measure). For example, with $d=1$ and node one the two interpolants are $1+k(x-1)$ and $1+(k/H)(x^H-1)$. Their integrated difference is exactly
$$
 \frac{k}{H}\,[X_{-\sigma}(3)-H X_\sigma(4)+(H-1)X_\sigma(3)] .
$$
This formula uses the reflected short measurement on the same thermal torus. Input uncertainty can widen the interval. The evaluator also intersects each square with its positive lower bound zero and the integrated upper chord $x^k\le1-k/H+(k/H)x^H$ for $x\ge0$. These intersections can reduce the returned width.

**Signed readout.** In the [original spin convention][fit], $p_\sigma$ is the full square, $G_{\sigma,EE},G_{\sigma,BB}$ the two individual squares, $Z_N$ the signed vacuum, and $\partial f(t)=[f(t+1)-f(t-1)]/2$. Apply interval arithmetic to the original identities
$$
 \begin{aligned}
 P/Z_N^2&=(\partial p_+)\partial(G_{-,EE}-G_{-,BB})
              -(\partial p_-)\partial(G_{+,EE}-G_{+,BB}),\\
 \widehat\delta/Z_N^2&=-p_+\partial(p_-+G_{-,EE}-G_{-,BB})
                       -p_-\partial(p_++G_{+,EE}-G_{+,BB}) .
 \end{aligned}
$$
A strictly positive lower endpoint or strictly negative upper endpoint certifies the corresponding sign. This requires certified input intervals under the full physical law. The finite transfer examples in the check have prescribed spectra.

Run `python3 -B ward_reflected_moment_bounds.py input.json` in this directory. The JSON keys are `period`, `nodes`, and `moments`. The last array is indexed by spin (plus, minus), increasing gap from $3$ through $3+d$, and direction (electric, magnetic, full); each entry is a pair of interval endpoints. Supply rational numbers as integers or quoted fractions. The output gives both signed intervals in squared-vacuum units. [Rational evaluator](ward_reflected_moment_bounds.py) · [Finite checks](check_ward_reflected_moments.py) · [Compact-reference endpoint application](reflected_compact_endpoint_certificate.md) · [Independent AI review](ward_reflected_moment_bounds_review.md)

[thermal]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/physical_ward_secants.md
[fit]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/physical_period/positive_mass_spin_order.md
