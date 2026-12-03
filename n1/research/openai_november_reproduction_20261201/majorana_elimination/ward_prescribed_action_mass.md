# A signed mass root on an exact adjoint Wilson action surface

Wilson–Majorana B08, [Issue 107][issue], input [9ec3cf28][input]. The November [QCD mass calibration][qcd] and [SU(5) normalization][su5] require both signed rows and vacuum on the same law. The [action excision][action] keeps an interval of actions of order $V/\beta$, where $V=N^4$, $3\mid N$ and $\beta=4\log N$. Fix any $s>0$. For all sufficiently large admitted $N$ the original Gibbs law restricted to a positive-volume adjoint tube can have its exact Ward zero at $m=-12/(25\beta)$ while the minimum fundamental action of every field in the tube lies within any prescribed positive tolerance of $sV/\beta$. The result also holds at each fixed $-1/2592\le m<0$. There is a surface version with the action **equal** to $sV/\beta$. Both laws sum every fundamental lift, and the signed denominator at the zero is strictly negative.

## Quantized fields with a continuous action adjustment

Use the two nested temporal words from the [signed mass-root proof][root] with $k$ negative layers. At the chosen mass their two values of $k$ bracket the critical real count by between six and twelve layers on each side. Apply the same integer flux multiple $l$ in both planes. Their uniform $12$ magnetic angle and signed $01$ electric angles are
$$
 \theta=2\pi l/N^2,\qquad \pm\alpha_k=\pm\theta/(1-2k/N).
$$
The temporal sum of electric angles is $N\theta$ for either word. The original magnetic and temporal seams raised to the same integer power give the periodic field in each case. Keep the direction-three toron and its charged sine gap as in [the flux calculation][flux]. Interpolate the two signed electric profiles linearly, preserving their sum at every parameter. Their ordinary positive layers now have a common angle $\alpha$ between the two endpoint amplitudes. The ratios $\alpha_k/\theta$ are bounded and positive since $k/N<1/100$ eventually.

Let $Q$ be the sum of $1-|q_p|$ over faces, with $q_p$ the fundamental half-trace. Prescribe the action first. For one reference word count $k$, solve on the small positive branch
$$
 \beta[2-\cos\theta-\cos(\theta/(1-2k/N))]=s-A/N
$$
in a continuous angle, then round $l$ to the nearest integer multiple index. The left side is increasing there, the continuous angle lies between positive constants depending on $s$ times $\beta^{-1/2}$, and integer rounding costs at most $C_s\sqrt\beta/N^2$. Along the whole interpolation the shift of $\beta Q/V$ from that reference is at most $C_s/N$. In fact the changes in $k$ are bounded by 24, changing the common unsigned angle by at most $C_s/(N\sqrt\beta)$. Only a bounded number of layers can interpolate between opposite signs, at cost at most $C_s/N$ in the scaled action. These constants can be taken independent of $A$ after imposing $s/2<s-A/N<s$. Choose $A$ larger than twice their sum. Then $s-\beta Q/V$ lies between two strictly positive constants times $1/N$ throughout the path.

Choose two adjacent ordinary positive layers whose two-layer window, neighboring clovers and translates through the three lags $t-1,t,t+1$, in both directions, are outside all negative supports; $t=N/3$. Such a window exists. For any one layer its forbidden offsets lie within a fixed number of sites of a negative layer modulo $t$; equivalently, from the merged negative support of size at most $k+24$ one removes at most three translates, each thickened by a fixed number of sites. More explicitly offsets that must be ordinary for the affected clover sites $0,1,2$ are $-1,\ldots,2$ at the center and $-2,\ldots,3$ near each of $\pm t$. There are at most sixteen forbidden base positions per negative layer, and $16(k+24)<N$ eventually. In this window replace $(\alpha,\alpha)$ by $(\alpha+\gamma,\alpha-\gamma)$. Their sum stays fixed. Choose $\gamma>0$ by
$$
 \frac{2\beta\cos\alpha}{N}(1-\cos\gamma)=s-\beta Q/V.
$$
This continuous solution has $c_s/\sqrt\beta\le\gamma\le C_s/\sqrt\beta$ for large $N$. Every half-trace of the resulting representative exceeds $1-C_s/\beta>0$. Hence its original action $E$, minimum over all center lifts $E_{\min}$ and $Q$ coincide. Their common value is exactly $sV/\beta$ all along the repaired path. Since $1-\mathrm{tr}_{\rm adj} U_p/3=(4/3)(1-q_p)(1+q_p)$ here, the scaled total adjoint action differs from $8s/3$ by at most $C_s/\beta$.

## The original clover response on this surface

Before center integration the electric clover is the sum of the sines on adjacent temporal layers. Its change is supported on three consecutive times. At each of the three lags the old clover at the translates of all three sites is the same constant $2\sin\alpha$, and the changed support misses its translates. Thus the change of each temporal autocorrelation $X_-,X_0,X_+$ is the same. In the conventions of the [original three row identities][root] its value is
$$
 \Delta X_\ell=\frac{2(2\sin\alpha)}{N}\,
        2[\sin(\alpha+\gamma)+\sin(\alpha-\gamma)-2\sin\alpha]
        =\frac{16\sin^2\alpha}{N}(\cos\gamma-1).
$$
Relative to $B^2=(2\sin\theta)^2$ it is bounded by $C_s/(\beta N)$. In particular $X_+-X_-$ is preserved. All six Ward rows still read the free neutral thermal line in the same two clover planes. The direction-three gap of the charged block survives every flux multiple since all perpendicular links are independent of that coordinate. The vacuum stays positive by continuation in mass.

On all fundamental lifts the odds per negative face are at most $e^{2C_s}N^{-8}$. The [closed surface and two-copy bounds][root] therefore change each one-face mean from one by at most $C_s N^{-44}$. Their connected covariance at the required separated times is below $e^{-cN\log N}$ for sufficiently large $N$, because each connecting or nonexact support has size at least $t-3$. These estimates are uniform in the path parameter; the means are independent of $m$. Factoring the single-face means perturbs the normalized $X_\ell/B^2$ and $Y_\ell/B^2$ by at most $C_s N^{-44}$, where $Y$ denotes the magnetic autocorrelations. The remaining absolute errors and their first mass derivatives cost at most a polynomial times $e^{-cN\log N}$ by the free neutral inverse norm.

In the root proof set $d=-m$, $a=1+m$, $r=a^t$. For either endpoint (before repair), the normalized numerator margin is at least $6(4+2H_N)/N$ in its uniform-profile units; $H_N$ is the thermal factor in the word equation (1) there. Equivalently the absolute margin is bounded below by $c_s f^2 d B^4/N$, where $f=a^{t-1}/(1+a^N)$. This follows directly from $P_0$ of size bounded below by $c f^2 d^2 B^4$ and $H_N\ge c/d$ at both prescribed mass scales. In the row expression $P=2f^2 A_Y(A_X-r^2 B_X B_Y/A_Y)$ with $A_X=aX_+-X_-/a$, $B_X=X_+/a-aX_-$ and the same definitions for $Y$, the equal three-lag shift changes $A_X,B_X$ by at most $C_s d B^2/(\beta N)$. Also $|A_Y|+|B_Y|\le C_s d B^2$. Hence the repair costs at most $C_s f^2 d^2 B^4/(\beta N)$, plus $C_s f^2 B^4 N^{-44}$ for the single-face means and the covariance error above. The latter two are smaller than the margin at $d=12/(25\beta)$ and at fixed $d$. Opposite endpoint signs survive on precisely the same action surface.

Uniformly along interpolation $c_s B^2\le X_\ell,Y_\ell\le C_s B^2$; for $Y$ the relative error from one is at most $C_s N^{-44}$. The [simple-zero derivative and denominator calculation][root] now applies without changing a spin trace. At a zero it gives $\widehat\delta\le-c_s f^2 r d B^4$ and $\partial_mP\le-c_s f^2 d B^4$ in the original restricted-vacuum units, with the event held fixed. The exponentially smaller covariance error survives the inverse backward-arc cost. On the running line $k/N\to0$, $X_\ell/B^2,Y_\ell/B^2\to1$, and the same calculation gives $a^{N/3}\partial_m(P/\widehat\delta)\to1/2$.

## Conditioning in the original measure

Take the full gauge and translation orbit in the adjoint link product, retaining all lifts. On a sufficiently small ambient tube every adjoint field has a representative with positive half-traces, hence $Q=E_{\min}$ there. The function $Q$ is Lipschitz with constant at most $CV$ for maximum link distance. Taking all tube radii below $e^{-N}$ and below the desired action tolerance divided by $CV$ preserves the endpoint and simple-root margins by the same signed normalized row and derivative estimates as in [the tube proof][root]. A single radius works along the compact path at fixed period. The integrals vary continuously with the center since positive-radius distance spheres of a compact orbit have zero volume. Thus one tube has the exact zero at the prescribed mass.

For exact conditioning, the derivative of $Q$ in the repair direction is $2N^3\cos\alpha\sin\gamma>0$. There is a common regular neighborhood of the compact family in the adjoint link product. In its level surface $Q=sV/\beta$ integrate intrinsic tubes using the coarea density $d\sigma/|\nabla Q|$ times the complete center-summed signed Gibbs weight. Here $d\sigma$ is the induced area in the product bi-invariant metric. This is the local disintegration of the original Haar integral at that level. Its density is smooth there, and the signed vacuum stays positive on sufficiently small tubes. Small intrinsic distance spheres again have surface measure zero by the almost-everywhere unit distance gradient off the orbit. Hence the same continuity argument gives a positive-surface-measure tube with a simple root at the exact prescribed mass and action. It uses no quotient by gauge stabilizers.

On every central Cartan representative the neutral color is covariantly constant on each spatial slice. On the shrinking tubes this trial field gives $\lambda_{\min}(H)\le C e^{-2N}$ by the link quadratic form. Thus the [simultaneous spatial cutoff][kinetic] removes these exact-action examples. The signed numerator on the complement under both cuts remains open.

## Vanishing of both Ward determinants inside the two cuts

There is a different field at every prescribed action $sV/\beta$ on which every spatial slice passes the kinetic cutoff. Take the three constant spatial fundamental links $U_j=\exp(i\varepsilon\sigma_j)$, $j=1,2,3$, with the Pauli matrices in the physical color representation, and temporal identity. Use $\sin\varepsilon=(s/(6\beta))^{1/4}$. Each of the three spatial commutators has real fundamental half-trace $1-2\sin^4\varepsilon$ by quaternion multiplication. All temporal faces have half-trace one. For sufficiently large $N$ all traces are positive, so
$$
 E_{\min}=Q=E=6V\sin^4\varepsilon=sV/\beta .
$$

For each spatial Fourier momentum the kinetic energy of a unit adjoint color vector is the sum over the three axes of $1-\operatorname{Re}[e^{ik_j}\langle \exp(2i\varepsilon J_j)\rangle]$. Here $J_j$ are the Hermitian spin-one generators of adjoint rotation, with eigenvalues $-1,0,1$, and the brackets denote the vector expectation. With $p_u$ the probabilities of these eigenvalues for one $J_j$, use $1-\cos(2\varepsilon l)\ge\frac12 l^2\sin^2(2\varepsilon)$ for $l=0,\pm1,\pm2$. This gives
$$
 1-|\langle \exp(2i\varepsilon J_j)\rangle|
 \ge \tfrac12\sum_{u,v\,\mathrm{eigenvalues}} p_u p_v[1-\cos(2\varepsilon(u-v))]
 \ge \tfrac12\sin^2(2\varepsilon)\operatorname{Var}(J_j).
$$
The sum of the three variances is $2-|\langle\boldsymbol J\rangle|^2\ge1$, by the spin-one Casimir and the norm of each unit-axis generator. For an upper bound take a highest-weight vector along axis three, momentum zero in directions one and two and the grid momentum nearest its compensating phase in direction three. Each transverse cost is $\sin^2\varepsilon$, since the transverse squared generator has expectation $1/2$. Thus on every time slice,
$$
 2\sin^2\varepsilon\cos^2\varepsilon
 \le\lambda_{\min}(H)\le2\sin^2\varepsilon+\frac{\pi^2}{2N^2},
 \qquad \lim_{N\to\infty}\sqrt\beta\,\lambda_{\min}(H)=2\sqrt{s/6}.
$$
This exceeds the [signed-excision cutoff][kinetic] eventually. The original vacuum is positive throughout $m>-2$. In a thermal time Fourier block $\gamma_0 D_m$ is the sum of a Hermitian matrix and $i\sin p_0$ times identity. The allowed grid excludes zero. Its possible $\pi$ block has $\operatorname{Re}D_m\ge(2+m)I$. Continuation from positive mass fixes orientation.

On every center lift all temporal faces are $\pm I$, so every electric clover and the original mixing row vanish exactly. The physical numerator and denominator both vanish even after complete center and translation integration. At fixed $N$ suitably small gauge- and translation-saturated adjoint tubes with the original signed normalization have both determinants smaller than any prescribed positive tolerance, while all slice gaps and any open action window around $sV/\beta$ retain strict margins. The center-averaged mixing row even has vanishing first differential on this homogeneous orbit. Translation invariance projects its linear variation to homogeneous variations. Along spatial variations at temporal identity all electric clovers stay zero. A homogeneous temporal variation is a color three-vector. Simultaneous spatial and color half-turns about each coordinate axis fix the background and both spin traces, and leave no invariant linear functional on that vector. The mixing row is therefore bounded by $C_N\eta^2$ within distance $\eta$ of the orbit; multiplying by the other bounded rows gives the same order for the normalized determinants of these tubes. These bounds exclude a pointwise absolute determinant margin based only on action and spatial coercivity. An integrated one-sided estimate is still possible.

Li Botao, human operator. OpenAI Codex calculation. Internal OpenAI Codex reviewer scope_review checked the flux quantization, root margins and coarea argument, supplied the two-layer repair and the homogeneous field, and checked the sharp spin-one floor and quadratic mixing obstruction. The [word replay][check] tests the thermal spin identities and the repair of the three autocorrelations.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/9ec3cf285e8c76f244213b3e80585290171fd390
[qcd]: ../qcd/MASS_BRIDGE.md
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
[action]: ward_low_action_excision.md
[root]: ward_center_mass_cost.md
[flux]: ward_matched_flux_orbits.md
[kinetic]: ward_local_curvature_gap.md
[check]: check_ward_center_mass_cost.py
