# A strict signed Ward slope and a width bound for the physical mass window

Use the unchanged [PR 75 condition RC, §§1–4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/437bce05fdfb2d49052d14d78b1ffa0555028145/n1/research/team_20261124/b08/README.md) with its full unsplit $\chi$ probe, signed Wilson normalization, original $S_0,T_0$, spatial sink sum, central time difference $\partial_0^c$, and spin projections $\ell_1,\ell_2$. Its six amplitudes are $s_i,\tau_i,c_i$, $i=1,2$. Take $N$ divisible by three, $t=N/3$, and $g^2=K_0/\log N$ at fixed positive $K_0$. On a fixed sufficiently small bare-mass interval about zero, at all sufficiently large $N$,

$$
 c_2>|c_1|,\qquad s_1+2\tau_1=\partial_0^c c_2<0,\qquad
 s_2+2\tau_2=\partial_0^c c_1,\qquad
 |\partial_0^c c_1|\le -\partial_0^c c_2+6c_2/N .                 \tag{1}
$$

In particular the actual mass-independent defect in PR 75 has $b_1+m c_1-2\tau_1>0$. On any sequence of propagating windows $J_N$ with $m\to0$ uniformly and $\inf_{m\in J_N}N^4c_2\ge c>0$ (its H5),

$$
 \sup_{m\in J_N}\frac{|\partial_0^c c_1|+|\partial_0^c c_2|}{c_2}
                  \le C\frac{\log N}{N}.                            \tag{2}
$$

For any interval of these masses on which RC is defined and $\partial_m\mathfrak m\ge\kappa>0$ (H3), write $\delta=c_1\tau_2-c_2\tau_1$ as in RC. With $m_-,m_+$ its endpoints, at least one of them satisfies

$$
  \frac{|\delta|}{c_2\sqrt{\tau_1^2+\tau_2^2}}
      \le \frac{2C\log N}{\kappa N(m_+-m_-)} .                     \tag{3}
$$

Thus a uniform nonzero angular separation of the measured columns at both endpoints permits width at most $C'\log N/N$ under H3 and H5. On a width at least $c' g^2$ the left side at one endpoint is at most $C''\log^2 N/N$. No sign of the second current combination or of the mass numerator is assumed here.

**Exact reduction.** In the source's conventions $T_0=\gamma_0\chi^E$ and $S_0=\gamma_0(\chi^B-\chi^E)$. Hence $S_0+2T_0=\gamma_0\chi$ before gauge or fermion integration. Left multiplication by $\gamma_0$ interchanges $\operatorname{tr}(C\,\cdot)$ and $\operatorname{tr}(C\gamma_0\,\cdot)$, giving both equalities of (1). The complete timeslice Ward identity of RC gives the stated defect sign from $b_1+m c_1=-s_1$ when the strict slope is proved.

**Positive forward parity projections and their strictness.** Write $P_\pm=(I\pm\gamma_0)/2$ for the temporal spin projectors. Cyclicity of the spin trace identifies $(c_2\pm c_1)/2$ with the trace on $P_\pm$ of the full $\chi$ two-point matrix multiplied by the temporal adjoint. The order is the later column followed by the earlier barred row. For a plaquette blade $\Gamma=\gamma_i\gamma_j$ the reflected orientation sign is $\sigma=-1$ on electric blades and $+1$ on magnetic ones, and $\gamma_0\Gamma\gamma_0=\sigma\Gamma$, $\Gamma^\dagger=C^{-1}\Gamma^T C=-\Gamma$. Thus the reflection of the whole $\chi$ gives exactly $\bar\chi\gamma_0$ in this pairing. Translation invariance turns the spatial sink sum against a point into the double sum with both profiles $N^{-3/2}$. Each projected pairing therefore has the positive neutral spectral sum of the corresponding spatially averaged open kernel.

We verify that both projected kernels, and the one-step difference of the full kernel with its time translate, are nonzero at every indicated original bare mass. Use the [auxiliary exterior-mass test](critical_mass_full_reflected_ward_rank.md), with the marked intervals wide enough for the one-step difference. The electric boundary cuts retain the original complete open operators; for the difference the two placements give $L_m A-A L_m$ up to a common injective neutral padding on both sides, where $A$ is the open $\chi$ kernel and $L_m$ is the original uniform-mass electric transfer. The auxiliary real part has a deterministic lower bound $h/2>0$ at fixed positive exterior mass $\mu$ as in that proof. Its local convergence to the flat layered Wilson inverse times the massless Maxwell curvature covariance extends to the **whole spatial sum at zero momentum**. Indeed the polynomial expansion of $(D^\dagger D)^{-1}D^\dagger$ on the gapped interval has error $C_h e^{-c_h n}$ at degree $n$ and spatial range at most $2n+1$. This bounds the true inverse between points at spatial distance $R$ by $C_h e^{-c'_h R}$ on every auxiliary history. The clover factors divided by $g$ have uniform second moments at every face. Cauchy–Schwarz therefore gives a summable uniform spatial tail at each of the finitely many time offsets. This proves the zero-momentum auxiliary limit at fixed $\mu$.

At limiting marked mass zero, send $\mu\downarrow0$ in that flat layered covariance. Each local flat inverse has a uniform upper bound $C\int d^3k/W_s(k)<\infty$ from the nonnegative mass and spatial Wilson term, as in the auxiliary proof. The centered lattice Maxwell clover covariance at these fixed time offsets is bounded by $C(1+R)^{-4}$ in the spatial separation $R$. Its four-dimensional Fourier multiplier is the lattice curl projection times trigonometric clover polynomials. Near momentum zero, derivatives of order $j$ on the annulus of radius $v$ cost $C_jv^{-j}$. Partitioning dyadically, each annulus contributes $C v^4\min(1,(vR)^{-5})$ by five integrations by parts in a largest spatial coordinate. Their sum has the asserted decay; the smooth complement has faster decay. This summable three-dimensional majorant and local inverse convergence give the ordinary massless zero-spatial-momentum free kernels as $\mu\downarrow0$. The same bound applies to one-step translations and either external spin projector.

The free Maxwell–gluino cut at fixed total spatial momentum zero integrates photon momentum $q$ against gluino momentum $-q$ with positive spectral weights. Near $q=s\hat3$, with transverse polarization $\hat2$, the [exact clover pole calculation](reflected_physical_ward_gram.md) gives $M_\chi u=2s\gamma_2\gamma_0 u+O(s^2)$. Here $u$ limits to a unit spinor in the $-1$ eigenspace of $i\gamma_0\gamma_3$. The leading output also lies in a single eigenspace of this involution, since $\gamma_2$ commutes and $\gamma_0$ anticommutes with it. Each temporal projector consequently has squared norm one half on that unit leading output. Both projected amplitudes are nonzero on an open three-dimensional momentum patch at small fixed $s>0$. The one-step difference multiplies the full amplitude by the nonzero thermal-translation factor $e^{-(E_{\rm g}+E_{\rm f})}-1$ there, where both positive free one-particle energies are nonzero. All three free reflected norms are strictly positive at a fixed disjoint gap. First choosing $\mu$ small and then a fixed compact marked-mass neighborhood of zero preserves all three positive auxiliary tests by continuity of the gapped inverse and the spatial tail. Reinstating the true uniform exterior transfer proves that each projected open kernel is nonzero and that some full-kernel matrix element connects unequal transfer eigenvalues. Normalizing the auxiliary clovers by $1/g$ for this test multiplies the original kernels by a nonzero scalar and leaves these rank statements intact.

**Signed spectral slopes.** In the original thermal theory write $E=\log(\lambda_i/\lambda_j)$ for a pair of neutral transfer states. Pad both copies of $\chi$ symmetrically about their centers to a fixed duration $d_0$. The weights at the midpoint $N/2$ of the two projected positive spectral sums are their squared matrix elements times $(\lambda_i\lambda_j)^{N/2-d_0}/Z_0$. Let $W$ denote their sum and $D$ their difference at each pair, so $W\ge |D|$. At time $t$ their factors relative to the midpoint are $e^{qE}$ with $q=N/2-t$. Time reflection, including the antiperiodic sign of the isolated sink gluino, gives $c_2(N-t)=c_2(t)$ and $c_1(N-t)=-c_1(t)$ by the [original spin-reflection argument](thermal_antipode_ward_rank.md); the full spinor probe obeys the same transformation as its magnetic part. Average the two equal expressions for each amplitude at any disjoint integer time. Then

$$
 \begin{aligned}
 c_2(t)&=\sum_{i,j\;\mathrm{transfer\ states}} W\cosh(qE), &
 c_1(t)&=\sum_{i,j\;\mathrm{transfer\ states}} D\sinh(qE),\\
 -\partial_0^c c_2(t)&=\sum_{i,j\;\mathrm{transfer\ states}}W\sinh(qE)\sinh E, &
 -\partial_0^c c_1(t)&=\sum_{i,j\;\mathrm{transfer\ states}}D\cosh(qE)\sinh E .
 \end{aligned}
$$

The original projected sums are strictly positive and some $W>0$ occurs at $E\ne0$ by the preceding tests. Thus $c_2>|c_1|$ and $-\partial_0^c c_2>0$ for $q>0$. For $q\ge1$ and $v=|E|$, $\sinh v\le\sinh(qv)/q$, so $e^{-qv}\sinh v\le\cosh(qv)/q$. Using $\cosh(qv)-\sinh(qv)=e^{-qv}$ and $|D|\le W$ gives the last inequality in (1) at $q=N/6$. This argument uses reflection only at integer times, including at the two neighboring times, and covers odd $N$ as well.

On H5 take the [complete Ward transfer-energy restriction](critical_mass_full_ward_energy_tail.md) at the three physical gaps $t,t-1,t+1$ with absolute error at most $N^{-7}$. On the retained transitions $|\sinh E|\le C\log N/N$. All summands defining $c_2$ are positive, so the retained slopes in absolute value are bounded by $C c_2\log N/N$. The lost derivative is bounded by half the sum of the two deleted positive endpoint tails at $t\pm1$, since $|D|\le W$ and the deletion region is invariant under $E\mapsto-E$. Dividing by the H5 lower bound proves (2), uniformly on the stated window.

**Effect on the mass fit.** Inserting the two exact equalities into RC gives

$$
 \mathfrak m=\frac{\tau_1\partial_0^c c_1-\tau_2\partial_0^c c_2}{\delta} .
$$

At either endpoint the absolute numerator is bounded by $C\sqrt{\tau_1^2+\tau_2^2}\,c_2\log N/N$ by (2). The H3 lower slope makes the difference of the two endpoint masses at least $\kappa(m_+-m_-)$. At one endpoint $|\mathfrak m|$ is therefore at least half that quantity, yielding (3). Since $c_2\le\sqrt{c_1^2+c_2^2}\le\sqrt2c_2$, the left side is within a factor $\sqrt2$ of the ordinary absolute sine of the column angle. Rank of the distinct reflected three-source fit does not fix this angle in RC.
