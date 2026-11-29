# Independent review of the finite-mass Ward integrands

Human operator Li Botao. Independent AI reviewer OpenAI Codex, transfer_review. Issue 149, original Wilson–Majorana B08.3, 28 November 2026, Los Angeles. I checked the Cartan construction against the [original current](../../../../stage30_20261124/wilson/ward/current_and_ward.md), the [raw numerator and fitting determinant](../../b08_actual_tuning_20261128/tuning/sources/original_condition.md) and the [original pilot contractions](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e0e4f72639e84002fb0f0be4a149721ce29d8c09/n1/research/october_ym_majorana_20261124/wilson/ward_ensemble/ward_sample.py). The bounds arbitrarily close to the vacuum pair and the positive-mixture extension below are contributions of this reviewer. Each history has its full original Berezin integral. A readout in the intermediate free-spinor calculation is divided by that history's vacuum Pfaffian, whose positivity is checked below.

## Spinor calculation and orientation

In a Cartan link field the transported color in its common diagonal direction is constant. For spatially constant sink clovers in that direction the spatial sum selects zero spatial momentum. With $a=1+m$, the eigenvalues of the time propagator at displacement $0<u<N$ in the positive and negative $\gamma_0$ spaces are respectively
$$
 G_+(u)=\frac{a^{N-u-1}}{1+a^N},\qquad
 G_-(u)=-\frac{a^{u-1}}{1+a^N}.
$$
These invert $a-T_0^\dagger$ and $a-T_0$ respectively. The negative sign is the antiperiodic wrap. Each projector has spin trace two.

The quantized static field has plaquette $\exp(-2\pi i\sigma_3/N^2)$ in plane 12, including the spatial seam. For example take $U_2(x)=\exp(-2\pi i\sigma_3 x_1/N^2)$ and $U_1(x)=\exp(2\pi i\sigma_3 x_2/N)$ on $x_1=N-1$, equal to one on the other slices. The two corner seams differ by an integral multiple of $2\pi$ in the phase. The four oriented leaves give $b=2\sin(2\pi/N^2)$ in the generator $T_3=-i\sigma_3/2$. The magnetic probe has spin matrix $b\gamma_1\gamma_2$. Its transpose under charge conjugation supplies the minus sign in the contraction. Since $\gamma_1\gamma_2$ commutes with $\gamma_0$ and squares to $-1$, the readouts at $t=N/3$ are
$$
 c_1=2b^2(G_++G_-)(t),\qquad c_2=2b^2(G_+-G_-)(t),\qquad \tau_1=\tau_2=0 .
$$
The magnetic supercurrent inserts $\gamma_0$ on the right of the magnetic spin matrix. The centered derivatives of $G_+$ and $G_-$ are $-L G_+$ and $L G_-$, with $L=(a-a^{-1})/2$. Thus $s_i=-L c_i$ for both original readouts.

For the electric history take $U_1(s)=\exp(-i\sigma_3\varphi_s)$, with the two pulses at $1,t-2$. The electric color clover is $e(s)=\sin(\varphi_{s+1}-\varphi_s)+\sin(\varphi_s-\varphi_{s-1})$. At amplitudes $\varepsilon$ and $\pm\varepsilon$, $e(0)=\sin\varepsilon$, $e(t-1)=\mp\sin\varepsilon$, and $e(t)=e(t+1)=0$. With the full electric probe $e(0)\gamma_0\gamma_1$, the $T_0$ sink is $e(s)\gamma_1$. Multiplication in the prescribed order and the earlier-slice centered coefficient $-1/2$ give
$$
 \tau_1=e(0)e(t-1)(G_+-G_-)(t-1),\qquad
 \tau_2=-e(0)e(t-1)(G_++G_-)(t-1).
$$
The electric $s_i=-\tau_i$ and $c_i=0$. Contracting the magnetic history in the first factor and the electric history in the second yields the reduced ordered determinant
$$
 -4b^2e(0)e(t-1)\,[G_+(t)G_+(t-1)+G_-(t)G_-(t-1)] .
$$
The reduced ordered numerator is $L$ times this expression. Reversal of the histories contributes zero to each kernel, so symmetrization divides both by two. Their bracketed factor is positive throughout the cap. I independently evaluated the literal four-spin traces with exact rational arithmetic at $N=36,39,42$ for $m=-1/2592,0,1/2592$. All nine cases give these signed identities.

## Full Pfaffian and exact restricted mass

Take the static deformation to the identity with trivial temporal links. At antiperiodic temporal momentum $p_0$, $\gamma_0D_W$ is Hermitian plus $i\sin p_0$ times the identity. The only possible exceptional mode is $p_0=\pi$ at odd $N$. Its Hermitian part *before* multiplying by $\gamma_0$ is at least $(2+m)I$. No zero occurs along this deformation. The free oriented Pfaffian continues to large positive mass with positive sign. For the pulse deformation use $\varepsilon_N=\sin(\pi/(2N))/16$. For $x_\mu=1-\cos p_\mu$ the free squared singular value is
$$
 m^2+2(1+m)\sum_{\substack{\mu=0,\ldots,3\\\mathrm{axes}}}x_\mu
 +2\sum_{\substack{\mu<\nu\\\mathrm{axis\ pairs}}}x_\mu x_\nu
 \ \ge\ m^2+4(1+m)\sin^2\!\left(\frac{\pi}{2N}\right).
$$
The change of the two direction-one hops along the deformation has norm at most $4\sin\varepsilon_N$, strictly below the free smallest singular value on the full cap. Thus both original Pfaffians are strictly positive for every admitted $N$, also at $m=0$.

A positive mixture supported on these two kinds of histories, with positive weight for each and a common choice of the sign of $e(0)e(t-1)$, obeys the integrated identity $s_i=-L c_i-\tau_i$. This holds even when the positive weights depend on mass or on a coarse output configuration. The explicit mixed determinant and its sign give $\widehat\delta\ne0$ after the two independent integrations. The exact original quotient for this restricted measure is $\mathfrak m=L$, with its root at $m=0$. One may average over gauge transformations of the histories since each contracted observable is gauge invariant. A covariantly fixed Cartan direction and plaquette conjugacy class define a set of zero full product Haar measure here. The restricted identity gives no physical integral at positive coupling.

## Both signs arbitrarily close to the trivial gauge field

For a complementary magnetic history choose all links constant in space and time, with $U_1=\exp(-i\theta\sigma_1)$, $U_2=\exp(-i\theta\sigma_2)$, and the other directions equal to the identity. Write $c=\cos\theta$, $s=\sin\theta$ only in the following multiplication. The four based leaf quaternion vectors have entries $(\pm2cs^3,\pm2cs^3,2c^2s^2)$ with all four pairs of signs. Thus the exact magnetic clover in the original generator basis has solely color three with coefficient $4c^2s^2=\sin^2(2\theta)$. This field has no electric clover. Its Wilson matrix is spatially translation invariant, and its full inverse tends to the free inverse at fixed $N,m$ as $\theta\to0$. The static invertibility just proved holds throughout. Divide these magnetic readouts by $\sin^4(2\theta)$ to take the limit. Their values tend to the preceding *unit-strength* free magnetic values with all four spinor rows intact.

Scale the electric pulse amplitude down independently. After removing the factor $e(0)e(t-1)$, its reduced readouts are exactly the same at every nonzero amplitude. The limiting mixed determinant coefficient is strictly negative. The limiting numerator coefficient is this number times $L$, which is nonzero at either physical mass endpoint. Hence both choices of electric pulse sign realize strictly opposite signs for each **symmetrized** two-history kernel in every neighborhood of the trivial pair. The original Pfaffians and the positive Wilson weights preserve these strict inequalities. Continuity supplies open sets of positive Haar measure with each sign inside every region $S_W(U)+S_W(V)<\eta$, for every $\eta>0$ and every admitted finite $N$.

For a lawful October step, `StepData.chosen` gives a sum of one for the nonnegative tag likelihoods at each fine input. At least one is positive. Every finite output noise product is strictly positive, so the sum defining the density is strictly positive at every fine input and coarse output. Multiplication by the two independent coarse-output densities preserves the opposite integrand signs. This argument requires no continuity of the tags in the fine links; it uses each strict input region and positivity at every point of that region. For different fixed coarse outputs, attach their positive densities to the two histories consistently when symmetrizing. At the exhibited witnesses the reverse Ward kernel vanishes, so the same strict witness and nearby sign statements apply if the branch densities need comparison: by the finite product price bounds their ratios are locally bounded above and below on the entire fine space at the fixed cutoff. [Recovered noise and output comparison](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/e0e4f72639e84002fb0f0be4a149721ce29d8c09/n1/research/october_ym_majorana_20261124/october/OctoberOutputComparison.lean)

The original integrated numerator and its regular zero on the interacting logarithmic family remain open. This review supports no change to the score.
