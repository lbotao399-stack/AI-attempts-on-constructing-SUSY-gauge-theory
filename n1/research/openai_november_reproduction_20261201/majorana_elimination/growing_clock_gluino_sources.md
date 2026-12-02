# Growing time separations for three-gluino sources and the supersymmetry Ward force

Use the original signed Wilson–Majorana functional with $3\mid N$, $\beta=4\log N$, $|m|\le C/\beta$ and $m\ge-d_0(\beta)/2$ in the [signed microscopic interval][sign]. Here $d_0^{-1}=O(\beta)$ and the bad-set cofactor fraction $\varepsilon$ is at most $C\exp[-c(\log N)^2]$. These assumptions include $m=0$. Let $R$ count original time steps. For the single-site [charge spinor or cubic blade](local_charge_spinor_spectrum.md) use its literal [three-gluino symbol](finite_stencil_canonical_sources.md). For the supersymmetry Ward gauge-force spinor use the original $\beta\mathcal G$ and its disjoint-link cubic identity (3)–(4) in the [force calculation](wilson_force_cubic_spectrum.md). Write $H_N(R)$ for the corresponding positive diagonal, with the stated reflected spin projection for the force. Then for every sequence of integer $R\to\infty$ in the indicated window,
$$
 \begin{array}{c|c|c}
  \text{source} & \text{window} & \displaystyle\lim_N R^k H_N(R)\\ \hline
  O_s+O_s^\dagger & R=o(\beta^{1/6}),\quad k=9 &9/(2\pi^6)\\
  W & R=o(\beta^{1/6}),\quad k=9 &1/\pi^6\\
  \beta\mathcal G & R=o(\beta^{1/8}),\quad k=11 &252/\pi^6
 \end{array}                                                        \tag{1}
$$
The last reading holds uniformly for unit projected spin rows. The first two also hold for the Hermitian Euclidean combination in (2) of the source-symbol proof. We sharpen the [one-column estimate][earlier] using the same good event and positive scalar heat bound. All field integrations use the original normalization. The [November QCD insertion map][qcd] retains the marked coefficients before normalization. The [chiral cone product][cone] uses the reflected norm of an odd auxiliary mark to test doubled insertions.

## A two-sided estimate for rooted inverse entries

Let $\delta=\beta^{-1/2}$ and $L=\lfloor\beta^{1/4}\rfloor$. Use an embedded cube containing both endpoints and both cutoff supports, choosing the antiperiodic seam outside it. Heat domination in the [local inverse argument][inverse] bounds the inverse on the good set in quadratic form:
$$
 |l^\dagger D_m^{-1}r|\le4\,
 \|(H_0+d_0)^{-1/2}l\|_2\,\|(H_0+d_0)^{-1/2}r\|_2 ,
$$
where $H_0=(D_0(U)+D_0(U)^\dagger)/2$ is the original gauge kinetic Wilson scalar. It also gives the absolute spatial-coordinate kernel bound for $e^{-tH_0}$ by the scalar periodic heat kernel in four dimensions. At each plaquette the absolute law has uniformly bounded expectation of $\exp[\beta(1-\operatorname{tr}U_p/2)/2]$ by the [single-plaquette exponential bound and seam rotation][moments]. Thus every fixed $L^p$ norm of the chord is at most $C_p\delta$, uniformly at all positions and orientations. Use one ordered coordinate tree from the first vertex, with time first and the three spatial axes afterwards. Appending one spatial link commutes it past later spatial segments only. Appending a temporal link commutes it past the three spatial segments. At $z$ this fills the link loop with at most $C(1+|\boldsymbol z|)$ faces, where $\boldsymbol z$ is displacement from the common time axis. Unitary transport, telescoping and Minkowski give the bound $C_p\delta(1+|\boldsymbol z|)$ at either end, independent of the temporal offset. All incoming and outgoing unit rays from each vertex on that axis have identity transporter in this frame.

For any random spin-color row supported on a dyadic shell of radius $j\ge1$, suppose each site's $L^{2p}$ norm is bounded by $t$. The $L^{2p}$ norm of its $(H_0+d_0)^{-1/2}$ norm is bounded by
$$
 C_p t\left[j^3+\frac{j^4}{N^2\sqrt{d_0}}\right].                 \tag{2}
$$
Indeed on $0\le u\le j^2$ integrate the $\ell^2$ contraction times the squared row norm, whose $L^p$ is at most $C t^2j^4$. On $u>j^2$ integrate $C(u^{-2}+N^{-4})e^{-u d_0}$ times its squared $\ell^1$ norm, whose $L^p$ is at most $C t^2j^8$. This uses Minkowski and coordinatewise Hölder; shell maxima are unnecessary.

Let $f_y$ be the massless infinite free Wilson inverse column centered at $y$, cut off at $L$, equal to the free column within $L/2$. Use the analogous column $g_x$ for the adjoint at $x$. The cutoff has nearest-neighbor difference at most $C/L$. Take $R=|x-y|\le C\beta^{1/6}$, allowing fixed offsets in the source stencils. With unit basis rows $e_x,e_y$ in the common frame, set $r=e_y-D_m f_y$ and $l=e_x-D_m^\dagger g_x$. Exactly on the good set,
$$
 e_x^\dagger D_m^{-1}e_y=e_x^\dagger f_y+g_x^\dagger r+l^\dagger D_m^{-1}r .
                                                                    \tag{3}
$$
For either column its pointwise norm on a shell about its own center is $O(j^{-3})$, from the [dyadic free symbol estimate](wilson_force_cubic_spectrum.md). The shell error from differentiating the cutoff is $O(L^{-4})$. The $L^{2p}$ size of the other error per site is bounded by $C_p j^{-3}[\delta j+|m|]$. Applying (2) and summing dyadic shells gives a bound on both energy norms of
$$
 C_p\left[L^{-1}+\delta L+|m|\log(2L)\right]
 \left(1+\frac{C L}{N^2\sqrt{d_0}}\right)
 \ \le\ C_p\beta^{-1/4}.
$$
Hence the last term of (3) has $L^p$ norm at most $C_p\delta$ on the good set. For $g_x^\dagger r$ the shell costs $C L^{-3}$ because $g_x=O(L^{-3})$ there. The link perturbation costs at most
$$
 C_p\delta \sum_{z\ {\rm lattice\ sites}}
       (1+|z-x|)^{-2}(1+|z-y|)^{-3}\le C_p\delta
$$
by Hölder with exponents $5/2,5/3$. Both powers become five in dimension four. The mass term costs $C|m|$ by the same bound. Thus the difference between the physical inverse entry and its free massless value in this frame is at most $C_p\delta$ in $L^p$ on the good set, for each fixed $p$.

For any individual row within a fixed distance of either vertex use its own shifted free column in the same time-first frame. The bound on the spatial displacement on a shell about that row remains $Cj$. The one-link sources used here have identity spokes from both roots. In particular all internal and cross contractions throughout a Wick product are now compared in the same frame. In the estimates below $O_p(\delta)$ denotes an $L^p$ norm bound with a constant depending only on the fixed $p$ and stencils.

## Two marked differences on the same line

Equation (3) of the [Ward force calculation](wilson_force_cubic_spectrum.md) has one covariant first or second difference at each vertex, on a specified gluino. Both stencils have zero constant sum. A single such free difference improves the inverse column bound to $C(1+j)^{-4}$ by the dyadic Fourier estimate. For the following upper bound count a second difference only once. When the two marked rows are on the same cross line, its $L^p$ error is at most $C_p\delta/R$ for $2\le R\le C\beta^{1/8}$.

To prove this use (3) on the two difference-source vectors, with $f_y,g_x$ the cutoffs of the corresponding differenced free columns. All unit rays at both vertices are tree links; thus the source vectors are the actual covariant differences. Both energy norms from (2) now have the bound
$$
 C_p[L^{-2}+\delta\log(2L)+|m|],
$$
up to the same bounded finite-volume heat factor. Indeed the shell costs $L^{-2}$ and the inner shells sum $(\delta j+|m|)/j$ dyadically. Their product is at most $C_p\delta/R$ on this window. The cutoff term in the direct inner product now costs $C L^{-5}$. Its link term is at most
$$
 C_p\delta\sum_{z\ {\rm lattice\ sites}}(1+|z-x|)^{-3}(1+|z-y|)^{-4}
 \le C_p\delta(1+\log(2R)) R^{-3}.
$$
Split at the two balls of radius $R/2$, then into dyadic shells on their complement. The mass term obeys the same bound with $\delta$ replaced by $|m|$. Since both covariant difference stencils have already been included, these bounds in (3) prove the claimed error.

## The marked minors and the two clocks

After expanding the onsite [finite-stencil symbols](finite_stencil_canonical_sources.md), use the transported original $\lambda$ rows. Each spinor or blade monomial has three distinct root colors. Matrices $M^{-1}$ and $P^\dagger$ in the inverse symbol give only the indicated finite transported rows with scalar spin coefficients. Comparing the native mass-dependent coefficients to their zero-mass values costs $C|m|$. The centered force cubic has the same color antisymmetry. In the six-row Pfaffian every pairing either has three cross lines, or has one cross line and one internal line at each vertex. Each internal line is $O_p(\delta)$ for its distinct colors. For the three-cross terms substitute their free values of order $R^{-3}$ plus the $O_p(\delta)$ errors. Hölder gives for the spinor and blade an absolute error bounded by
$$
 C\left[\delta R^{-6}+\delta^2R^{-3}+\delta^3\right]+C\varepsilon. \tag{4}
$$
At the force, if the marks are on different lines, replacing one line leaves at least one free difference in the linear error. If they fall on the same line, apply the $\delta/R$ estimate on that line and the ordinary estimate on the other two. Thus on its window the linear error in (4) improves to $C\delta R^{-7}$. Terms with two internal pairs still obey the last two bounds of (4). Uniformity in the external spin row follows from finite spin dimension. The absolute good-event bounds transfer to the signed normalized readings by the [sign and cofactor estimate][sign]. On the exceptional set expand each fixed-degree minor in undivided basis coefficients with bounded link multipliers; apply the [local polynomial-minor argument][inverse] to each basis minor of that degree as its own absolute weight. Its one-link polynomial degree is at most 24, its bad fraction is at most $\varepsilon$, and on the good event the entry bound makes its absolute mass at most $C$ times the absolute vacuum mass. Thus its discarded mass costs $C\varepsilon$, including at exact kernels. The finite-row constants are independent of positions. The same estimate removes the signed vacuum normalization error on the free term.

On disjoint stencils the same calculation bounds the local mixed reading of the Ward force against one normalized magnetic clover–gluino. The complete four-row minor has one internal contraction of distinct colors at the cubic vertex and one cross contraction. The clover divided by $g$ has bounded $L^p$ norm for every fixed $p$ by the plaquette estimate. The normalized reading of $\beta\mathcal G$ against that clover–gluino thus has magnitude at most $C\delta(R^{-3}+\delta)+C\sqrt\beta\,\varepsilon$. This estimate precedes the spatial sum in the mass-tuning condition.

The free coefficients are those of the [charge spinor](local_charge_spinor_spectrum.md) and the [force cubic](wilson_force_cubic_spectrum.md). Their exponents in (1) now follow from (4) and the improved force error. For example dividing the force error by $R^{-11}$ costs at most $C[\delta R^4+\delta^2R^8+\delta^3R^{11}+\varepsilon R^{11}]$. For the true reflected spinor, averaging or shifting the literal clock by one preserves its leading limit. For the force keep its fixed slab and both native arcs.

Choose $R$ the integer part of a sufficiently small fixed multiple of $\beta^{1/6}$ for the spinor/blade or $\beta^{1/8}$ for the force. At $R$ and $2R$ the errors are then below half the corresponding free positive values for all large $N$. Log convexity of the true positive diagonal on its disjoint arcs gives, with constants independent of $N$,
$$
 H_N(N/3)\ \ge\ c R^{-k}\exp(-C N/R).                              \tag{5}
$$
The same estimate holds at the midpoint. For $W$ it also gives $\min(Z_+,Z_-)/Z\ge c R^{-18}\exp(-C N/R)$ by the [parity trace inequality](local_charge_spinor_spectrum.md).

## Spectral mass on a shrinking energy interval

Fix a disjoint lag $t_0$ independent of $N$. In the original positive transfer expansion of $H_N$ give to the oriented gap $s=\log(\lambda_i/\lambda_j)$ its positive weight at $t_0$, where $j$ is on the growing arc. Let $\nu_N$ be the part with $s>0$. For a sequence $R_N\to\infty$ in the relevant little-o window and each $z>0$, (1) gives $R_N^k H_N(\lfloor zR_N\rfloor)\to b z^{-k}$ with $b$ its tabulated coefficient. The nonpositive-gap contribution at this clock is nondecreasing in the clock. Bound it by the complete diagonal at $\lfloor M R_N\rfloor$ for fixed $M>z$ and then let $M\to\infty$ to see that its rescaled mass contribution vanishes. The remaining Laplace transform is monotone in the lag, so integer rounding and the fixed $t_0$ do not change the limit. Exponential tilting gives bounded mass on compact rescaled intervals; Laplace uniqueness gives the measure with density $b s^{k-1}/(k-1)!$ in the rescaled variable. In particular for every $h>0$,
$$
 \lim_N R_N^k\,\nu_N((0,h/R_N])=\frac{b h^k}{k!}.                 \tag{6}
$$
Each gap in this measure is between physical states of opposite fermion parity. The two clocks in (5) suffice for its lower bound; (6) uses every fixed multiple of $R_N$. The energy scale $\log N/N$ and the folded spin contrast at the fixed negative Ward endpoint still require separate estimates.

Li Botao, human operator. OpenAI Codex, B08/C14/E07 on [fafbbaa4][input], with distinct OpenAI Codex AI review and the marked-difference refinement by transfer_review. [Exact resolvent, Wick-power and thermal checks](check_growing_clock_sources.py)

[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/fafbbaa4dcd3391d91d0b318486d9113520edc1f
[earlier]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/40c57a8b6f3bcc23c97bb559039d0a211f7ff7c4/n1/research/openai_november_reproduction_20261201/majorana_elimination/odd_force_quantitative_fine_clock.md
[inverse]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/local_pfaffian_force.md
[moments]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/rooted_plaquette_reflection.md
[sign]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5884e998493c44981587568f31c21cfe000da252/n1/research/october_ym_majorana_20261124/wilson/signed_window/sign.md
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Finite/Core.lean#L49-L86
[cone]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Reflect/Cone.lean#L23-L36
