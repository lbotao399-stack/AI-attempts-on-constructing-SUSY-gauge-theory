# Spectrum of the complete spatially summed supersymmetry Ward breaking

Use the [original one-gluino Ward identity][rc], including its cubic term, and the positive transfer on both physical time arcs. Take $\beta=4\log N$, $3\mid N$, $0<b<77/100$, $m\ge-b/\beta$ within the bare cap, and lattice time separations
$$
 R\to\infty,\qquad R^8\beta^{-1/8}\to0,\qquad mR^3\to\lambda<\infty .
$$
Necessarily $\lambda\ge0$. Write $u=\chi^E+\chi^B$ for the full mass spinor, $z=\chi^E-\chi^B$, and $G_{\sigma,uu}(R)$ for the original positive full-spatial-sum norm in temporal spin $\sigma=\pm1$. The projector is $\Pi_\sigma=(1+\sigma\gamma_0)/2$ in the native reflected-spin convention. All comparisons below are ratios to this same measured norm; it has order $g^2 R^{-4}$ with a strictly positive limiting coefficient.

For a field on a time sheet, write $\partial_0^c v(t)=[v(t+1)-v(t-1)]/2$ and $\Delta_0 v(t)=v(t+1)-2v(t)+v(t-1)$. The native spatially summed Ward breaking is $B_0$ in the separated identity $\partial_0^c S_0+m\chi=-B_0$. Compare its projected mark $-\sigma\Pi_\sigma B_0$ to the same mark with $\Pi_\sigma\partial_0^c\Delta_0 u/40$ added. The later endpoint in each reading uses the displayed field. The earlier endpoint uses its reflected adjoint, including reversal of the time stencil. For every fixed $s>0$, at lag $\lfloor sR\rfloor$ their squared readings divided by $G_{\sigma,uu}(R)$ and multiplied by $R^6$ tend, respectively, to
$$
 \frac{315}{8s^{10}},\qquad \frac{63}{40s^{10}}.                      \tag{1}
$$
The component remaining after this time derivative has $1/25$ of the original squared spectral norm on every fixed nonempty interval of positive **rescaled transfer energies**. Its limiting mixed measure against the mass spinor vanishes on each such interval. The calculation uses the [November reflected product][cone] with the original signed vacuum and the [same-vacuum mass/current normalization][qcd].

## Spin-resolved plane at masses of order $R^{-3}$

Let $E$ denote a signed log ratio of transfer eigenvalues, oriented so that increasing the sink time gives the factor $e^{-tE}$. Put $y=RE$. Use the positive matrix of transitions for the two sources $(u,R^2z)$ in each spin. At lag $\lfloor sR\rfloor$ its limiting matrix in units of $G_{\sigma,uu}(R)$ is the $e^{-sy}$ integral of
$$
 \frac{y^3}{6}
 \begin{pmatrix}
 1 & y^2/40-\sigma\lambda/y\\
 y^2/40-\sigma\lambda/y & (y^2/40-\sigma\lambda/y)^2+y^4/38400
 \end{pmatrix}dy,\qquad 0<y<\infty .                                  \tag{2}
$$
Equivalently, the actual transition measures tilted at lag $R$ converge weakly to (2) multiplied by $e^{-y}$. The variable $y$ refers to the true transfer spectrum before passage to the limit.

To compute the flat integrals in (2), use $a,b_{\rm mag},c$ for the native electric, magnetic and mixed temporal-gamma weights at fixed momentum as in the [two-probe calculation](two_probe_ward_calibration.md). In spin $\sigma$ the unmixed weights are $a(1-\sigma x)$ and $b_{\rm mag}(1+\sigma x)$; the mixed weight $c$ is independent of $\sigma$. Here $x$ is the scalar-to-temporal Wilson pole ratio in that proof. The momenta of the photon and gluino are opposite. For $k=|\boldsymbol k|$ with $v=Rk$ fixed positive, $y=R(E_{\rm g}+E_{\rm f})\to 2v$, and $R^2 x\to2\lambda/y$ in the scaled integrand. In angular variables put $\alpha=(1+\sum_{i\ {\rm spatial\ axes}} n_i^4)/4$, where $\boldsymbol n=\boldsymbol k/k$. Relative to the common leading full weight, the electric-minus-magnetic mixed entry multiplied by $R^2$ tends to $\alpha y^2/16-\sigma\lambda/y$. The sphere mean of $\alpha$ is $2/5$.

For the lower diagonal at zero comparison mass, the full [two-plane radial and transverse moments][angular] give the relative Laplace coefficient $35/(64s^8)$, while its upper diagonal is $s^{-4}$. The leading lower weight is homogeneous of degree four relative to the upper weight. Thus its angular average is $y^4/1536$, since $\int y^7e^{-sy}\,dy/\int y^3e^{-sy}\,dy=840s^{-4}$ on $(0,\infty)$. The common amplitude and time residue have their massless limits at every fixed $y>0$. The mass-dependent change in the lower weight has two parts. The mixed clover weight is its value with unit gluino direction multiplied by $\sqrt{1-x^2}$. The two cross terms consequently add $x^2/4$ to leading order relative to the full weight. The spin-dependent part is $-\sigma x(a-b_{\rm mag})$ in the same common units. After the factor $R^4$, the respective coefficients are $\lambda^2/y^2$ and $-2\sigma(\lambda/y)(y^2/40)$ after angular averaging. The massless directional correction is of relative order $k^6$ and drops out of this scaling. This proves the lower diagonal since $1/1536-1/1600=1/38400$.

For domination before dilation one can use $v=Rk$. On a small momentum ball $R^4 x^2\le C(1/v^2+v^6/R^2)$ by the exact pole formula and bounded $mR^3$. Also $1-\sqrt{1-x^2}\le x^2$. The geometric massless lower weight is bounded by $C k^4$ relative to the leading order-$k^2$ polarization factors by the exact transverse determinant identity. These estimates are integrable with $v^3e^{-c_s v}dv$ including the mixed term by Cauchy–Schwarz. The complement has positive photon energy. In the running negative band the massless comparison applies, with $\lambda=0$. Thus the entire free matrix has the stated Laplace limit. The [quantitative physical two-plane comparison](full_spatial_ward_mass.md) costs at most $C R^8\beta^{-1/8}$ after this dilation and division by the true upper diagonal. This establishes the same limits for the signed physical rows.

For the spectral assertion, tilt each positive transition matrix at $R$ and divide by $G_{\sigma,uu}(R)$. Its tails are tight: in either signed direction use the bounds at $R/2$ and $2R$, respectively. The same argument at a smaller and larger positive time gives uniform integrability for each fixed further exponential tilt in the open range $s>0$. Rounding an intermediate time to an integer changes its multiplier by a factor tending to one on bounded $y$; the two outside tilts pay the tails. Uniqueness of the bilateral Laplace transform identifies every subsequential limit with (2) tilted at one. One may first apply this argument to each positive scalar polarization and recover the mixed entries. There is no limiting weight at $y=0$ or at negative $y$. Both thermal orientations were included in the finite measures.

## Original Ward breaking and the independent part of its norm

On transitions at the later endpoint, $-\partial_0^c$ acts by $\sinh E$ and $\Delta_0$ by $2(\cosh E-1)$. From $S_0=-\gamma_0 z$, the $\sigma$ projection of $-\partial_0^c z+\sigma m u$ equals $\sigma\Pi_\sigma(\partial_0^cS_0+m\chi)$. Therefore in every separated Ward correlation it equals $-\sigma\Pi_\sigma B_0$. The replacement at both ends follows by applying the original signed change of variables first at one end and then its reflected identity at the other. At all the lags used here the two enlarged supports are disjoint eventually. This identifies the measured separated two-point functions without dividing the gauge integral by a fieldwise Pfaffian.

Multiply the later mark by $R^3$. Relative to the two channels in (2), its coefficients tend to $(\sigma\lambda,y)$, ordered as $(u,R^2 z)$. Its cross coefficient against $u$ in units of the upper density is exactly $y^3/40$, since the two terms proportional to $\lambda$ cancel. The lower diagonal is $y^6/1536$. Adding $\partial_0^c\Delta_0 u/40$ to the later mark subtracts $y^3/40$ in this limit. With the reflected adjoint at the other end this leaves the positive weight $y^6/38400$. Thus the joint limiting measures for the mass spinor and the corresponding scaled Ward marks have diagonals and cross entries
$$
 \begin{array}{c|c|c}
      &\text{mixed density against }u & \text{squared density}\\ \hline
 -\sigma\Pi_\sigma B_0 &y^6/240 &y^9/9216\\
 -\sigma\Pi_\sigma B_0+\Pi_\sigma\partial_0^c\Delta_0u/40
                        &0 &y^9/230400 .
 \end{array}                                                         \tag{3}
$$
These are the densities of the transfer representatives at separated clocks. On compact rescaled energy intervals the discrete multipliers converge uniformly. For the full Laplace integrals use $R|\sinh(y/R)|\le |y|e^{|y|/R}$ and $2R^2|\cosh(y/R)-1|\le y^2 e^{|y|/R}$. All resulting polynomial moments are paid by exterior time tilts at $s/2$ and $2s$. Since $\int_0^\infty y^9 e^{-sy}dy=9!s^{-10}$, (3) gives (1).

In the limiting transfer representation, multiplication of $u$ by a bounded function of the rescaled energy generates a subspace. The second mark in (3) is orthogonal to the closure of this subspace by its zero cross measure. The multiplier $y^3/40$ times $u$ belongs to this closure at every strictly positive time tilt by truncation. Hence (3) computes the orthogonal projection of the complete breaking at this resolution. No cutoff-dependent minimization over arbitrary energy filters is needed. The displayed derivative is a fixed, local time stencil for the tests of this projection.

The two Ward marks can also be tested simultaneously. In the order mass spinor, unmodified breaking, derivative-corrected breaking, a coefficient vector $(d_1,d_2,d_3)$ has scaled squared density equal to $y^3/6$ times
$$
 |d_1+d_2y^3/40|^2+|d_2+d_3|^2 y^6/38400.
$$
Its integral over any positive-width interval in $(0,\infty)$ is strictly positive for every nonzero vector. The first polynomial can vanish on an interval only when $d_1=d_2=0$, and then the second term forces $d_3=0$.

There is a quantitative statement at $t=N/3$ for the original unscaled rows. Fix a band $0<a<A<\infty$. By (3), on this band at lag $R$ the Gram of the mass spinor and both $R^3$-scaled Ward marks, evaluated with their current representatives, has a strictly positive lower in units of $G_{\sigma,uu}(R)$. Endpoint masses vanish in the limiting band measure. The original transfer multiplies every band weight by at least $e^{-A(t-R)/R}$ on moving to $t$. Undoing the dilation and using the separated Ward identity proves a lower bound $c_{a,A}g^2 R^{-10}e^{-A(t-R)/R}$ for the least eigenvalue of these three unscaled rows there. In particular the squared reading of the corrected mark has this lower bound after subtracting any linear combination of the other two rows. This physical-clock result gives the size of a positive Gram. The sign of the different two-history numerator at the fixed lower mass remains open.

## Least residual after fitting both original current columns

One can test the original Ward rows directly, allowing both fit parameters to vary. In the same physical ensemble let $\nu$ be the mass coefficient multiplying $\chi$, and $A$ the coefficient multiplying $\partial_0^c T_0$. Test the projected complete residual $\sigma\Pi_\sigma(\partial_0^c S_0+A\partial_0^c T_0+\nu\chi)$ against its reflected adjoint at separation $\lfloor sR\rfloor$ for fixed $s>0$. Divide this squared reading by $G_{\sigma,uu}(R)$ and multiply by $R^6$. Writing $a=R^2A$ and $d=R^3(\nu-m)$, its three finite quadratic coefficients and their linear and constant partners give the limiting polynomial
$$
 \int_0^\infty \frac{y^3 e^{-sy}}{6}
 \left[\left(\frac{y^3}{40}-\frac{ay}{2}+\sigma d\right)^2+
                         \frac{y^6}{38400}\right]dy .                  \tag{4}
$$
Indeed $T_0=\gamma_0(u+z)/2$. The later multiplier for $R\partial_0^c(u+z)/2$ tends to $-yu/2$ in the joint norm: the $z$ term carries the extra $R^{-2}$ from (2). The original unmodified breaking supplies the two terms in the first row of (3). This proves coefficient convergence, including all cross terms by real polarization. The coefficient matrix of $(a,d)$ is uniformly positive for large $N$: its limit is the Gram of $-y/2,\sigma$ in the positive density in (4). Thus minimization over all real finite-cutoff parameters commutes with this limit by solving the two nonsingular normal equations.

For a single spin the minimizing $a,\sigma d$ tend to $9/(2s^2),6/s^3$ and the minimum tends to $81/(8s^{10})$. For one common $A,\nu$ in both spins take the arithmetic mean of the two consistently normalized readings. Its minimizer instead satisfies
$$
 R^2 A\longrightarrow\frac{21}{10s^2},\qquad
 R^3(\nu-m)\longrightarrow0,\qquad
 \min_{A,\nu}\ \frac12\sum_{\sigma\ {\rm temporal\ spins}}
    \frac{R^6\,G_{\sigma,{\rm residual},{\rm residual}}(\lfloor sR\rfloor)}
         {G_{\sigma,uu}(R)}
         \longrightarrow\frac{693}{40s^{10}} .                        \tag{5}
$$
Here $G_{\sigma,{\rm residual},{\rm residual}}$ is the squared reading of the projected residual just specified. For the constants use $s^4\int_0^\infty y^{3+j}e^{-sy}\,dy/6=(3+j)!/(6s^j)$. In a single spin the normal equations project $y^3/40$ on $1,y$. Averaging both spins cancels the terms linear in $d$ and projects only on $y$. In the smaller mass range with $mR^4$ bounded, take the [original mass and current fit](two_probe_ward_calibration.md) at the same $s=1$ clock. Its $a\to3/2$ and $d\to0$ in (4) give $153/8$ for the limiting squared reading.

The three scaled physical rows for this calculation are $u$, $R\sigma\Pi_\sigma\partial_0^c T_0$, and $R^3\sigma\Pi_\sigma(\partial_0^c S_0+m\chi)$. On each fixed positive-width band $[a_0,A_0]\subset(0,\infty)$ their limiting Gram is strictly positive. If its quadratic form vanishes, the $y^6/38400$ term first kills the breaking coefficient. A linear polynomial in $y$ then kills the other two. The band propagation argument above gives at $N/3$ a squared-residual lower bound $c_{a_0,A_0}g^2R^{-10}e^{-A_0(t-R)/R}$ **simultaneously for all** real $A,\nu$. This estimates the original complete residual tested on itself in the running mass strip. The physical RC reads two other signed projections and requires their mass quotient on the full tuning trajectory.

Li Botao, human operator. OpenAI Codex, Wilson–Majorana B08/C14/E07 on [f2b5b920][input], Issue 107. Distinct OpenAI Codex AI review and contributions by transfer_review on the spin-resolved mass term, positive spectral remainder, time stencil adjoint and separated Ward substitution. [Spectral coefficients and finite stencil check](check_full_ward_breaking_spectrum.py)

[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/f2b5b920b2d3b3d37685752c02ddc6ad6b41dfdb
[rc]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1/n1/research/cliff40_20261126/15/b08_bv_electric_row_20261129/signed/inputs/original_condition.md
[angular]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/reviews/subpole_microscopic_residue.md
[cone]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Reflect/Cone.lean#L23-L36
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Finite/Core.lean#L55-L86
