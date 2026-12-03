# The physical pressure coefficient at zero and running negative Majorana mass

Li Botao, human operator. OpenAI Codex, Wilson–Majorana B08/C14/C18, [Issue 107][issue]. Input [754083e6][input] with [the simultaneous positive-valence estimate][sim]. The November massive-QCD [integrated norm][qcd] and chiral SU(5) [normalized marked functional][su5] require control of the original partition. We use the ordinary Wilson action, the original oriented adjoint Pfaffian and the antiperiodic temporal seam.

Take $3\mid N$, $V=N^4$, $\beta=4\log N$, $0<b<77/100$ and $|m|\le1/2592$. Let $Z_m$ be the signed partition, $p_m(I)$ the Pfaffian at identity links, $Z_{\rm g}$ the pure Wilson partition and $c$ the [momentum integral (2)][coefficient]. Uniformly over $-b/\beta\le m\le\beta^{-1/60}$ within the cap,
$$
 \left|\frac{\beta}{V}\log\frac{Z_m}{p_m(I)Z_{\rm g}}-c(0)\right|
 \le C_b\beta^{-1/120},\qquad c(0)\le-\frac9{413}.                     \tag{1}
$$
This includes $m=0$ and $m=-12/(25\beta)$ for $12/25<b<77/100$. On the larger interval $[-b/\beta,1/2592]$ the scaled logarithm minus $c(m)$ tends uniformly to zero.

## A square-root bound along a narrow plaquette strip

Put $\delta=\beta^{-1/2}$ and $K=\max(1,\lfloor\beta^{1/8}\rfloor)$. In the tree obtained by traversing the four coordinate directions in order, consider a link at graph distance at most $r$ from the root, with $1\le r\le C\beta^2$ in an embedded patch. Its adjoint transport in this frame is a rotation matrix $R_e$. Under the positive physical sea law at $1/\beta\le m\le\beta^{-1/60}$,
$$
 \big(\mathbb E_m\|R_e-I\|_{\rm HS}^2\big)^{1/2}
 \le C\delta\left(\sqrt{1+r}+\frac{1+r}{\sqrt K}\right).              \tag{2}
$$
Here $\|\cdot\|_{\rm HS}$ is the Hilbert–Schmidt norm on the three real adjoint colors. In restoring coordinate order, commute the appended step past each subsequent straight coordinate segment. This produces at most three straight rectangles, each of width one. The ordered product of their suitably transported boundary holonomies gives the framed link. Cut a rectangle into intervals of length $k\le K$ on its long side. For one interval, take the transports of the $k$ elementary leaves along one straight side to its endpoint. Their ordered product is the rectangle holonomy up to inversion or conjugation. For each pair the intermediate transports cancel to a straight word along the side. Choosing a uniformly translated corner or reversing a face gives its translated or oppositely oriented elementary curl. A change from that side to the corner convention in [the angular covariance bound (4)][angular] costs at most $C\delta(1+k)^2$ in a paired scaled moment by the chord and Hölder bound. This also covers the end corners.

In the Maxwell comparison the summed imaginary faces divided by $\delta$ have variance at most $k$ per color: their face coefficient vector has squared counting norm $k$ and the curl covariance is an orthogonal projection. The elementary faces all lie in the same plane. By [the like-plane angular estimate][angular] the variance error is at most
$$
 Ck^2\{[\delta\log(2+\beta)]^{2/3}+\delta(1+K)^2\log(2+\beta)\}
 \le Ck .
$$
Indeed $K[\delta\log(2+\beta)]^{2/3}$ and $\delta(1+K)^3\log(2+\beta)$ tend to zero. In returning to the product of adjoint rotations the $L^2$ nonlinear error is at most $C\delta^2 k^2$ by the fourth face-chord moments, the quadratic remainder for each quaternion adjoint action and the product telescope in [the local hopping proof][sim]. Thus one segment has chord norm at most $C\delta\sqrt{k}+C\delta^2 k^2\le C'\delta\sqrt{k}$. In the product of the segment holonomies all outer transports preserve this norm. For a rectangle of length $l$, summing over the full $K$-segments and its remainder costs at most $C\delta(l/\sqrt K+\sqrt{\min(l,K)})$. Summing the at most three rectangles proves (2).

## Matching the free and physical mass derivatives

Still take $1/\beta\le m\le\beta^{-1/60}$. On every history the covariant Wilson half-Laplacian $W$ is positive and $\operatorname{Re}D_m=W+m$. If $l,r$ are two rows, then
$$
 |l^\dagger D_m^{-1}r|
 \le \|(W+m)^{-1/2}l\|_2\,\|(W+m)^{-1/2}r\|_2 .
$$
This follows by conjugating $D_m$ by $(W+m)^{-1/2}$; its real part becomes identity. Take the infinite **matched-mass** free Wilson inverse column and adjoint column at the common trace site. Multiply each by a cutoff equal to one up to $B/2$ and zero at $B=\lceil\beta^2\rceil$, with first differences bounded by $C/B$. Write the resulting columns as $f,g$ for a fixed spin-color unit row $e_x$. They satisfy $|f(z)|+|g(z)|\le C(1+|z-x|)^{-3}$ with constant uniform down to zero mass by [the free symbol estimate][symbol]. For $r_x=e_x-D_m f$, $l_x=e_x-D_m^\dagger g$, the exact identity is
$$
 e_x^\dagger D_m^{-1}e_x=e_x^\dagger f+g^\dagger r_x+
                                       l_x^\dagger D_m^{-1}r_x .        \tag{3}
$$
Take the real part and sum over the twelve coordinate rows. The temporal spin seam can be moved outside this patch.

On a dyadic shell of radius $s\le 2B$, a residual with pointwise $L^2$ norm $t$ has energy norm bounded in $L^2$ by $Ct s^2\min(s,m^{-1/2})$. Indeed the $m$ floor gives $tm^{-1/2}s^2$. The [periodic heat estimate (2)][two] gives $Cts^3(1+s/(N^2\sqrt m))$, whose last factor is bounded here. The cutoff commutator has size $CB^{-4}$ on its outer shell and energy norm $CB^{-1}$. At the other sites (2) bounds the link residual by $C\delta s^{-3}(\sqrt s+s/\sqrt K)$. There is no mass mismatch. Dividing the shells at $s=m^{-1/2}$ therefore bounds each full residual energy norm by
$$
 C\left[B^{-1}+\delta\left(m^{-1/4}+
               \frac{1+\log B}{\sqrt{Km}}\right)\right].
$$
Below the dividing scale the two shell powers are $\sqrt s$ and $s/\sqrt K$. Above it the first term is summable from its lower endpoint and the constant $1/\sqrt{Km}$ occurs at most $C(1+\log B)$ times. Cauchy–Schwarz bounds the expectation of the last term in (3) by the square of this display.

In $g^\dagger r_x$ perform the **color trace before estimating**. Both free columns are color scalar. At each forward or backward changed hop the color factor is exactly
$$
 \operatorname{tr}_{\rm adj}(R_e-I)
 =\operatorname{tr}_{\rm adj}(R_e^T-I)
 =-\tfrac12\|R_e-I\|_{\rm HS}^2 .
$$
The shell contains at most $Cs^4$ sites, and the product of the two free column bounds costs $Cs^{-6}$. By (2) the traced hop error on that shell is at most $C\delta^2(s^{-1}+K^{-1})$. The cutoff commutator costs $CB^{-3}$ after pairing with the other column. The infinite free diagonal differs from the flat thermal diagonal by $C/N$ uniformly in this mass range: the [thermal mesh estimate][sim] uses the integrable bound $C\,\mathrm{dist}(p,0)^{-2}$ on the momentum derivative of the massive free inverse as well. Multiplication by $1/2$ is the Majorana mass derivative. Translation invariance and (3) yield
$$
 \frac1V\left|\partial_m\log\frac{Z_m}{p_m(I)Z_{\rm g}}\right|
 \le C\left[B^{-2}+N^{-1}
   +\frac1\beta\left(1+m^{-1/2}
                +\frac{(1+\log B)^2}{Km}\right)\right].                \tag{4}
$$
In particular the upper bound is integrable over the entire intervening mass interval with the required scaled cost:
$$
 \frac{\beta}{V}\int_{1/\beta}^{\beta^{-1/60}}
     \left|\partial_m\log\frac{Z_m}{p_m(I)Z_{\rm g}}\right|dm
 \le C\left[\beta(B^{-2}+N^{-1})
       +\beta^{-1/120}+\frac{(1+\log\beta)^3}{K}\right]
 \le C'\beta^{-1/120}.                                                 \tag{5}
$$
From $-b/\beta$ to $1/\beta$ the signed bound [equation (5) of the microscopic comparison][sim] adds at most $C_b\beta^{-1/2}$ to the same scaled integral. At $\beta^{-1/60}$ the two Jensen bounds in [the simultaneous theorem][sim] give $c(\beta^{-1/60})+O(\beta^{-1/60}\log^{14}\beta)$. The [bounded first derivative of $c$][coefficient] pays the displacement to $c(0)$. This proves (1).

For the uniform assertion on the whole interval, a sequence of masses attaining a nonvanishing error has a subsequence converging in the bare cap. At a positive limit use the [fixed positive-mass pressure][coefficient]. At zero apply (1) below $\beta^{-1/60}$ and the positive-sea Jensen bounds of [the simultaneous theorem][sim] above it. The finite negative branch ends at $-b/\beta$. The result gives the original **signed partition** on the running negative branch. The sign of the physical Ward numerator with its two current insertions and independent histories remains open.

## Volume limit and a marked gauge action

Let $s$ denote the stiffness and $n\ge4$ the target thermal period. Denote the signed, pure and flat log pressures per site in infinite volume by $p(m,s)$, $p_{\rm g}(s)$ and $F(m)$. The [signed thermodynamic estimate (1)][thermo] and its pure counterpart cost $C/n+C\log(2+s)/n^4$ in passing to either volume limit. The flat thermal pressure costs $C/n$, uniformly in the bare cap, by the free logarithm mesh estimate there.

For sufficiently large real $s$ choose $N=3\lfloor e^{s/4}/3\rfloor$ and $\beta_N=4\log N$. Then $0\le s-\beta_N\le4\log(1+3/N)$. The target interval $[-b/s,s^{-1/60}]$ lies inside the one in (1) at $\beta_N$. First take the pressure comparison from the $N$-torus to infinite volume at $\beta_N$. Each of the two infinite-volume gauge pressures is 12-Lipschitz in stiffness. Indeed the all-antiperiodic thermodynamic proof in [the thermal-pressure calculation][thermo] uses one axis outside each marked plaquette plane, bounding that plane's one-slice defect between zero and two. Changing the six couplings in succession pays $12|s-\beta_N|$. The flat pressure is stiffness independent. The change of the scaling prefactor costs $O((s-\beta_N)/\beta_N)$ by (1). Returning to the prescribed $n$ gives, throughout that same mass interval intersected with the bare cap,
$$
 \begin{aligned}
 |s[p(m,s)-p_{\rm g}(s)-F(m)]-c(0)|&\le C_b s^{-1/120},\\
 \left|\frac{s}{n^4}\log\frac{Z_m(s)}{p_m(I) Z_{\rm g}(s)}-c(0)\right|
 &\le C_b\left(s^{-1/120}+\frac{s}{n}
                         +\frac{s\log(2+s)}{n^4}\right).               \tag{7}
 \end{aligned}
$$
Thus the same coefficient holds with the volume limit taken first, or with $s/n\to0$.

Let $E$ be the sum of the original six plaquette defects per site over the whole torus. Fix the bare mass and the period across $s\in[\beta,(1+h)\beta]$, where $0<h\le1$. Write $\langle E\rangle_{m,s}$ and $\langle E\rangle_{{\rm g},s}$ for the full signed and pure readings. The common mass interval includes
$$
 -\frac{b}{(1+h)\beta}\le m\le[(1+h)\beta]^{-1/60}
$$
inside the bare cap. Exact finite-volume differentiation of the partition functions inserts $-E$. Consequently (7) at just the two endpoints gives
$$
 \frac{\beta}{h n^4}\int_\beta^{(1+h)\beta}
    \left(\langle E\rangle_{m,s}-\langle E\rangle_{{\rm g},s}\right)\,ds
 =\frac{c(0)}{1+h}
  +O_b\!\left(\frac{\beta^{-1/120}+\beta/n+
                           \beta\log(2+\beta)/n^4}{h}\right).          \tag{8}
$$
For $h\to0$ with $\beta^{-1/120}+\beta/n=o(h)$ this converges to $c(0)\le-9/413$. Both finite-volume partitions are positive, so their energy readings are continuous. There is a stiffness $s_*\in[\beta,(1+h)\beta]$ at which $s_*^2 n^{-4}(\langle E\rangle_{m,s_*}-\langle E\rangle_{{\rm g},s_*})\to c(0)$ along any such sequence. Equation (8) specifies a stiffness average for the signed plaquette observable. A pointwise limit at the prescribed stiffness $\beta=4\log n$ would require control of its variation within this interval.

Distinct OpenAI Codex AI reviewer `transfer_review` independently verified (7)–(8), including the thermodynamic stiffness comparison, spin seams, mass interval, sign and prefactor.

The strip estimate and zero-mass argument were developed jointly by OpenAI Codex and the distinct internal OpenAI Codex AI reviewer `scope_review`. The reviewer checked (2), the heat-floor shell split, the fixed cutoff, the color trace and the mass integral. [Exact geometry and exponent replay](check_simultaneous_pressure.py)

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/754083e61b016004fcf2ecfa3fafdd1ecddb4b28
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Reservoir/Norm.lean#L17-L21
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
[sim]: simultaneous_pressure_curvature.md
[coefficient]: endpoint_pressure_curvature_coefficient.md
[angular]: full_spatial_ward_mass.md
[two]: growing_clock_gluino_sources.md
[symbol]: spatial_window_ward_mass.md
[thermo]: signed_thermal_pressure_limit.md
