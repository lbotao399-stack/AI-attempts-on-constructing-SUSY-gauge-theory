# Complex mass and stiffness derivatives of the restricted Ward products

Issue 149, Wilson–Majorana B08.3. Li Botao, human operator. OpenAI Codex, calculation. Use the [maximizing sheet restriction](two_sheet_price.md) on the physical cubic lattice. Let $V=N^4$, $\beta=4\log N/K$ with fixed $K>0$, and let the real mass satisfy $\max(-1/2592,-12/(25\beta))\le m\le1/2592$. Write $z,w$ for displacements of the bare mass and stiffness, respectively. Use the Wilson weight $\exp[-(\beta+w)E]$ where $0\le E\le12V$ is the sum of the six plaquette defects per site. Each restriction keeps the same measurable choice of maximizing increments at all parameters. This choice depends only on the fundamental half-traces, since the common positive real stiffness cancels from the maximizing inequalities. All restricted and unrestricted *undivided* finite integrals extend to entire functions of $z,w$ by compactness and the Grassmann polynomial.

## Uniform cost of differentiating the physical fiber

On a fiber freezing all temporal links and a bounded number of spatial time slices, the [angular comparison and mass restoration](conditional_angular_forest.md) use $\operatorname{Re}D_{\rm aux}\ge H=\theta W+hI$ with fixed $\theta>0$ and $h\ge c/\beta$. The same lower bound holds for the entire nonnegative cap by adding a nonnegative scalar to the bare mass. The one-link derivative of the positive forced Pfaffian still costs a constant, by this form inequality and the single-site heat bound. The flat cap entropy, angular test, Neumann bad event and original local charge insertions are identical at each mass. Thus both the signed conditional vacuum comparison and the exponentially small joint bad-box estimates hold uniformly on this interval.

For the auxiliary Wick coefficient of any list of rows, square its Pfaffian and apply the determinant Gram bound to $H^{1/2}D_{\rm aux}^{-1}H^{1/2}$ of norm at most one. Each of the two Gram factors contains one copy of each row's $H^{-1/2}$ norm, up to the unitary charge and real-conjugate row identifications. The Wilson Laplacian commutes with them in the real adjoint representation. The square root leaves one such norm per row. A unit row supported at a single site costs at most $C$ by the four-dimensional scalar heat diagonal, including its zero-mode contribution $1/(Vh)$. An unrestricted unit external row costs at most $C\sqrt\beta$. These estimates include simultaneous local pairs on arbitrary distinct charge slots. [Original local Wick bound and heat estimate][wick]

At each site the skew mass matrix is a sum of six unit charge pairs. Multilinearity gives a factor $1+C|z|$ for each of the $6V$ slots in the absolute expansion. Undoing the auxiliary bonus $d$ on bad boxes costs the additional product of $1+Cd$ over their charge slots; coincident selections that vanish may still be counted in this upper bound. Its expectation in the auxiliary fiber vacuum is bounded by the joint defect estimate, uniformly before the fixed links are integrated. Dividing by the real signed fiber vacuum therefore bounds the absolute continuation of each vacuum or unit two-row cofactor by
$$
 C\beta^j(1+C|z|)^{6V}\exp[12V(-\operatorname{Re}w)_+],
 \qquad j=0,1,                                                       \tag{1}
$$
times that fiber vacuum. Here $j$ counts external charge pairs, and the positive part is $x_+=\max(x,0)$. The stiffness factor bounds the absolute value of the complex Wilson multiplier pointwise. For deviations from $z=w=0$, bound the terms containing at least one displacement by $C\beta^j[(1+C|z|)^{6V}e^{12V|w|}-1]$. In the stiffness series this uses $|e^{-wE}-1|\le e^{12V|w|}-1$. No complex measure is used as a reference probability.

For each pair of candidate times in the same plane, the indicator of a nonpositive sum of its two actual sheet scores is bounded by the deletion multiplier at the **real** $\beta$. Freeze the four slices at the ends of those sheets before applying (1), plus the bounded number of clover slices if needed. The deletion multiplier is fixed on this fiber. Integrate (1), apply the [two-sheet transfer price](two_sheet_price.md#deleting-the-two-marked-sheets) to the resulting real signed vacuum, and sum the $3N\binom N2$ possible pairs. The excluded vacuum and row integrals gain the factor
$$
 3N\binom N2\left[\frac{\beta}{2 I_1(\beta)}\right]^{2N^2}          \tag{2}
$$
relative to (1), now in units of the original real vacuum $Z_N$. The unrestricted rows obey (1) in those same units. For the Ward products expand a difference of products across its two independent histories. At least one factor carries (2); each history carries its own factor (1). The same proof handles any bounded terminal readout of the normalized October history whose fine-field pullback is held fixed as $z,w$ vary.

## Derivatives and zeros

Take any radii $r_N$ with $V r_N/(\beta N^2)\to0$. Uniformly for $|z|,|w|\le r_N$, the differences of the two *raw* Ward products between the original and restricted measures obey
$$
 \limsup_{N\to\infty}\frac1{\beta N^2}\log
 \frac{\sup_{|z|,|w|\le r_N}(|\Delta P|+|\Delta\widehat\delta|)}
      {Z_N^2\lambda^2}\le-2 .                                       \tag{3}
$$
The mass supremum on the stated real interval is also allowed. Here $\lambda$ is the smaller least physical spin-Gram eigenvalue at the real center; its inverse costs at most $e^{O(N)}/g^2$. The original winding and the full current are retained. For a fixed complex stiffness in this disk, if the modulus of the restricted raw numerator on a simple closed contour in mass exceeds the error bound from (1)–(2), Rouché's theorem gives the same number of numerator zeros inside, counted with multiplicity. It requires that verified contour margin.

For a homogeneous stiffness shift the Wilson pressure gives a larger range. Let $M_z(s)$ be the integral of the absolute mass-shifted vacuum or cofactor against $e^{-sE}$, on either the excluded or the full set. For $|z|\le1$ the bounded Wilson matrix and its exterior powers give $M_z(\beta/2)\le e^{CV}Z_{\rm g}(\beta/2)$, where $Z_{\rm g}$ is the unmarked pure gauge integral. The [original pressure bounds][pressure] give $Z_{\rm g}(\beta/2)/Z_{\rm g}(\beta)\le e^{CV+CN^3\log\beta}$ and $Z_N\ge e^{-CV}Z_{\rm g}(\beta)$. For $t=(-\operatorname{Re}w)_+\le\beta/2$, Hölder's inequality yields
$$
 M_z(\beta-t)/Z_N\le [M_z(\beta)/Z_N]^{1-2t/\beta}\exp(CVt/\beta).
$$
Consequently (3) also holds uniformly for $|z|\le r_N$, $(-\operatorname{Re}w)_+\le s_N$ with $r_N=o(\beta/N^2)$ and $s_N=o(\beta^2/N^2)$. The exponent added at the half-stiffness endpoint is $o(\beta N^2)$ and $1-2s_N/\beta\to1$.

For *normalized* products take $|z|,|w|\le c_0/V$ with $c_0>0$ sufficiently small and independent of $N$. The deviation bound after (1), with $j=0$, gives $|Z(m+z,\beta+w)/Z_N-1|<1/4$. Equation (2) then bounds the restricted and unrestricted vacuum difference by less than $Z_N/4$ for large $N$. Both complex vacuum moduli exceed $Z_N/2$ (with a strict choice of the constants). Subtracting the two ratios now gives (3) on this disk for the difference between the actual fitted products in their respective vacuum units, with only $\lambda^2$ left in its denominator.

For $|z|\le c_0/V$ the unrestricted absolute vacuum obeys $Z_N/2\le |Z(m+z,\beta)|\le M_z(\beta)\le C Z_N$. Since $|e^{-wE}-1|\le e^{|w|E}-1$, the same interpolation gives
$$
 |Z(m+z,\beta+w)-Z(m+z,\beta)|
 \le M_z(\beta-|w|)-M_z(\beta)
 \le C Z_N[\exp(CV|w|/\beta)-1].
$$
After decreasing $c_0$ this gives the normalized estimate throughout $|z|\le c_0/V$, $|w|\le c_0\beta/V$, using (2) and interpolation for the excluded vacuum. The unrestricted and excluded cofactor bounds are polynomial times their respective sheet factors there: the interpolation costs $e^{O(1)}$, and changing the power of (2) costs $e^{O(\beta N^2/V)}$.

At the real center take $a$ mass derivatives and $b$ stiffness derivatives. Cauchy's inequality on these two circles costs at most $a!b!(V/c_0)^a[V/(c_0\beta)]^b$. If $a+b=o(N^2)$, the logarithm of this cost is $o(\beta N^2)$, since $\beta=4\log N/K$. Thus every such mixed derivative of the difference of the normalized products retains upper rate $-2$ in real $\lambda^2$ units. The derivatives are applied before that final division. The physical tuning signal and the location of any zero on the real mass interval remain open.

[Independent review](../reviews/sheet_mass_jets_scope.md)

[wick]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/funded_cell_source_bound.md

[pressure]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/signed_window/physical_running_pressure.md
