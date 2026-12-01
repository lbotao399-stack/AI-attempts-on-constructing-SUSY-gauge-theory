# The full charged Pfaffian response on the physical clock

For the two electric pulse histories in the [Ward calculation](cartan_holonomy_ward.md), set the four additional holonomies to identity. Write $p_{++},p_{+-}$ for their original oriented vacuum Pfaffians at the same bare mass. Every charged spatial momentum contributes to the coefficient below. There is no conditioning on an occupation number. Here the time seam is the original antiperiodic seam, before any extra temporal holonomy average.

For any real $\mu$, take $N=3t\to\infty$ and $Nm\to\mu$. For $k=2\pi n$, $n\in\mathbb Z^3$, set $\lambda=(\mu^2+|k|^2)^{1/2}$, and use the two temporal images at separation $t-3$:
$$
 A_\lambda=\frac{e^{-\lambda/3}-e^{-2\lambda/3}}{2(1+e^{-\lambda})},
 \qquad B_\lambda=\frac{e^{-\lambda/3}+e^{-2\lambda/3}}{2(1+e^{-\lambda})}.
$$
Then
$$
 \lim N^2\log\frac{p_{++}}{p_{+-}}
  =\frac{\pi^2}{32}
    \sum_{n\in\mathbb Z^3\,{\rm spatial\ modes}}
    \left[B_\lambda^2+\left(1-\frac{2k_1^2}{\lambda^2}\right)A_\lambda^2\right]. \tag{1}
$$
At $\lambda=0$ the second term is zero. The convergence is uniform for bounded $Nm$ against the right side evaluated at $Nm$. The same limit holds for $N^2(1-p_{+-}/p_{++})$. Every mode has a positive summand since $B_\lambda^2-A_\lambda^2=e^{-\lambda}/(1+e^{-\lambda})^2$.

At either fixed nonzero bare mass in the cap let $a=1+m$, $E=|\log a|$ and $c_a=(2+a-a^{-1})/(4a\sinh E)$. The corresponding limit is
$$
 \lim \sqrt N\,e^{2E(t-3)}\log\frac{p_{++}}{p_{+-}}
 =\frac{\pi^2}{64a^2}\left(\frac{3}{8\pi c_a}\right)^{3/2}.              \tag{2}
$$
Equation (2) includes the original negative endpoint $m=-1/2592$. Its limit is uniform over the four added Cartan holonomies and holds also for the ratio of their Haar-averaged Pfaffians.

## Eliminating all but the two pulse slices

The two charged eigenspaces of the Cartan adjoint action are dual. In their ordered Majorana bilinear the diagonal charged blocks vanish by charge invariance, and the two off-diagonal blocks are negative transposes. Taking the Pfaffian gives one charged Dirac determinant times a field-independent orientation and charge factor. This follows directly from saturating each positive-charge variable with one negative-charge variable. The neutral Pfaffian is common to the two histories. The electric-to-flat interpolation is nonsingular on the mass cap since the pulse perturbation has norm at most $4\sin\epsilon_N$ and the free gap is at least $(m^2+4a\sin^2(\pi/(2N)))^{1/2}$. Both physical vacuum weights are positive. [Original thermal gap][cartan] · [Massive-QCD partial Gaussian integration][schur]

At a spatial momentum $p=2\pi n/N$ in a centered fundamental cube, put $\theta=2\epsilon_N$ for the adjoint pulse angle. The charged spatial Wilson block shifts its first momentum to $p_1+\eta\theta$ at a pulse with sign $\eta$. Its change is
$$
 V_\eta=(\cos p_1-\cos(p_1+\eta\theta))I+
       i\gamma_1(\sin(p_1+\eta\theta)-\sin p_1).
$$
Let $G(u)$ denote the free time-to-time inverse at this momentum, and $d=t-3$. The matrix determinant lemma on the two slices expresses the original determinant relative to flat as an eight-spin-component determinant, with diagonal blocks $I+G(0)V_\eta,I+G(0)V_\xi$. Taking the Schur complement leaves their two determinants times
$$
 \det\big[I-G(d)T_\eta G(-d)T_\xi\big],
 \qquad T_\eta=V_\eta(I+G(0)V_\eta)^{-1}.                               \tag{3}
$$
Cyclicity of the determinant moves the last diagonal inverse to this position. In the full product of single-slice determinants, reversing the pulse sign leaves the factor unchanged by spatial parity $p\mapsto-p$ and spin conjugation by $\gamma_0$. Thus only (3) contributes to the log ratio. This cancellation is exact before expansion in $\theta$.

Write $A=a+\sum_{i\,{\rm spatial\ axes}}(1-\cos p_i)$ and $2A\cosh\omega=A^2+1+\sum_{i\,{\rm spatial\ axes}}\sin^2p_i$. For $0<d<N/2$ the two Fourier coefficients are
$$
 G(\pm d)=\frac1{2A(1+e^{-N\omega})}
 \left[
 \frac{A-\cosh\omega-i\gamma\cdot\sin p}{\sinh\omega}
       (e^{-d\omega}-e^{-(N-d)\omega})
 \ \pm\gamma_0(e^{-d\omega}+e^{-(N-d)\omega})\right].                   \tag{4}
$$
This convention takes the kernel with Fourier phase $e^{ip_0 d}$. Exchanging the two signs of the time gamma leaves (3) and the traces below invariant. The zero frequency uses the continuous limit. The [slice estimate](cartan_holonomy_ward.md) gives $\|G(0)\|\le1/A$, $\|G(\pm d)\|\le2e^{-d\omega}/A$. The geometric series for the inverse in (3) yields $T_\eta=\eta\theta(\sin p_1+i\gamma_1\cos p_1)+O(\theta^2)$ uniformly in momentum and in the cap. The log determinant is given by the convergent power series about the identity since the subtracted matrix in (3) has norm at most $C\theta^2e^{-2d\omega}<1/2$ for sufficiently large $N$. Its terms of order at least two have total magnitude bounded by $C\theta^4e^{-4d\omega}$. Hence the difference of the two connected log determinants is
$$
 -2\theta^2\operatorname{tr}\big[G(d)(\sin p_1+i\gamma_1\cos p_1)
                  G(-d)(\sin p_1+i\gamma_1\cos p_1)\big]
       +O(\theta^3 e^{-2d\omega}).                                      \tag{5}
$$
The constants here apply at the original pulse amplitude and need no finite-volume determinant lower bound.

## Physical mass scaling and fixed bare mass

For each fixed $n$, if $Nm\to\mu$ then $N\omega\to\lambda$, and (4) tends to
$$
 A_\lambda(\mu-i\gamma\cdot k)/\lambda\ \pm B_\lambda\gamma_0.
$$
At the joint origin the first term tends to zero because its matrix quotient is bounded and $A_\lambda\to0$. The spin trace of $(\mu-i\gamma\cdot k)\gamma_1(\mu-i\gamma\cdot k)\gamma_1$ is $4(\lambda^2-2k_1^2)$. The two terms linear in $\gamma_0$ trace to zero. Since $N\theta\to\pi/16$, (5) gives the summand and prefactor of (1). For domination use $2A(\cosh\omega-1)=(A-1)^2+|\sin p|^2$. Near $p=0$ this gives $\omega\ge c|p|$. Away from zero compactness gives the same inequality uniformly at small $|m|$, since the spatial Wilson term excludes the doublers. Thus the scaled contribution is bounded by $C\exp(-c|n|)$ including the error, uniformly for $Nm$ in compact sets. Summation proves (1) and its compact uniformity.

At $m=0$, cubic symmetry in (1) replaces $k_1^2/|k|^2$ by $1/3$ on each nonzero shell. Put $x=\exp(-2\pi|n|/3)$. The sum including $n=0$ becomes
$$
 \frac{\pi^2}{96}\sum_{n\in\mathbb Z^3\,{\rm spatial\ modes}}
       \frac{x^2(1+x+x^2)}{(1+x^3)^2}.                                 \tag{6}
$$
The [rational replay](check_charged_pulse_response.py) bounds (6) strictly between $92262611455310/10^{15}$ and $92262611455311/10^{15}$ using 15,625 modes and the infinite tail. The zero momentum alone supplies $\pi^2/128$.

For (2), the exact positive identity for $2A(\cosh\omega-\cosh E)$ in the [slice calculation](cartan_holonomy_ward.md) gives $\omega\ge E+c_m|p|^2$ on the centered cube for fixed $m\ne0$, with $c_m>0$. Its second-order expansion is $\omega=E+c_a|p|^2+O_m(|p|^4)$. Relative to the direct arc, the second arc of (4) is bounded by $e^{-(N-2d)E}$. As $p\to0$ the coefficient of the direct arc tends to $(\operatorname{sgn}(m)I\pm\gamma_0)/(2a)$. The leading term in (5) divided by $\theta^2e^{-2d\omega}$ therefore tends to $4/a^2$ on the scale $p=2\pi n/N$, $n/\sqrt N$ bounded. The cubic error after the same division tends uniformly to zero. The Gaussian upper bound and the spatial momentum Riemann sum give
$$
 N^{-3/2}\sum_{p\,{\rm spatial\ modes}}e^{-2d(\omega-E)}
 \longrightarrow
 \int_{\mathbb R^3} e^{-(8\pi^2 c_a/3)|y|^2}\,d^3y
 =\left(\frac{3}{8\pi c_a}\right)^{3/2}.
$$
For four arbitrary Cartan holonomies the spatial momenta form a translated grid. The Gaussian Riemann limit is uniform in its fractional offset. A temporal twist gives the thermal images phases of unit modulus, with the relative correction bounded by $C_m e^{-E(N-2d)}$ after extracting the direct arc. The direct propagation phases cancel between the two factors in (5). The fixed-mass free singular floor over all spatial and temporal twists is at least $|m|$, by the free Wilson symbol. For all sufficiently large $N$ every pulse and every one-slice interpolation therefore preserves the positive Pfaffian.

There is a further single-slice term at a fixed spatial twist. For the temporal twist under consideration put $g_\eta(p)=\log\det(I+G(0;p)V_\eta(p))$ with the analytic branch at zero pulse. Spatial parity gives $g_-(p)=g_+(-p)$ at this same temporal twist. These functions extend analytically in any one spatial momentum to $|\operatorname{Im}p_i|\le3E/4$, keeping the other coordinates real. Indeed the complex shift changes the free Wilson operator by at most $e^{3E/4}-1$ from the two orthogonal spin projections in that direction. On the given cap this is strictly less than $|m|$. The inverse norm in the strip is consequently at most $[|m|-(e^{3E/4}-1)]^{-1}$, uniformly also in the time twist and in $N$. The pulse still has norm at most $C_m\theta$ there. Thus $|g_\eta|\le C_m\theta$ for sufficiently large $N$. Shifting a coordinate with largest Fourier index shows that the coefficient at $\nu$ has modulus at most $C_m\theta e^{-3E|\nu|_\infty/4}$. The constant coefficients agree by parity. Summation on a translated spatial grid retains only multiples of $N$ in every Fourier index, with phases of modulus one. Its net one-pulse log difference is bounded by $C_m N^3\theta e^{-3EN/4}$. Multiplication by $\sqrt N e^{2Ed}$ sends this error to zero. This proves (2) uniformly in all four twists. The ratio of the integrals is a positive weighted mean of the pointwise ratios for sufficiently large $N$, so it has the same logarithmic limit. The gauge-integrated Ward sign still requires the other gauge configurations.

Li Botao, human operator. OpenAI Codex derivation. Distinct OpenAI Codex AI reviewer transfer_review independently verified the Majorana multiplicity, spin traces, convergence bounds and both coefficients on input [c5fc46b7][input]. [Exact Schur and coefficient replay](check_charged_pulse_response.py)

[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/c5fc46b7f2e0f88316d67a1b1575296d3e7c2f72
[cartan]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/375d6163f41b28920b69e719b300b5aaa38eb3a5/n1/research/cliff40_20261126/15/b08_center_ward_20261128/cartan_fields.md
[schur]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Grass/Schur.lean#L57-L78
