# Absolute pressure of the physical Ward determinants at the negative endpoint

Wilson–Majorana B08, [Issue 107][issue], input [0d15ff0b][input]. The November massive-QCD lemma **sheer** bounds a tested insertion by its integrated absolute norm. The chiral SU(5) lemma **paid** expresses a marked reading with its own partition under its ferry and test-family hypotheses. We estimate the absolute norm for the two original Majorana histories and keep the signed partition in the physical reading. [QCD source][qcd] · [Chiral source][su5]

Take $m=-1/2592$, $N=3t\ge36$, $V=N^4$, $\beta=4\log N$. Let $F=uP+v\widehat\delta$ be the **integrand** of a contrast of the undivided numerator and denominator, with $u^2+v^2=1$. Use the [six signed rows](single_history_ward_moments.md), all four clover leaves, the centered differences and the antiperiodic gluino. Average translations independently in the two histories, with or without symmetrizing their order. For product Haar probability $dU_1\,dU_2$ put
$$
 M_F(s)=\iint |F|e^{-s(E_1+E_2)}\,dU_1\,dU_2,\qquad
 E_i=\sum_{\substack{p\\\mathrm{plaquettes}}}(1-\operatorname{tr}_{\bf2}U_{i,p}/2).
$$
Here $s$ varies only the gauge weights. Uniformly on the unit circle of coefficients, for $s=\beta,\beta/2$ and all sufficiently large admitted $N$,
$$
 e^{-C_m V}s^{-9V}\le M_F(s)\le e^{C_m V}s^{-9V}.                       \tag{1}
$$
The coefficient $-9$ of $V\log\beta$ holds even for a sequence of contrasts chosen to cancel the signed mean.

## Two evaluations of the original kernel

Use the [uniform electric and magnetic flux](ward_matched_flux_orbits.md) in both histories. Put $B=2\sin(2\pi/N^2)$, $a=1+m$, $\kappa=(a-a^{-1})/2$, $f=a^{t-1}/(1+a^N)$ and $b=a^{N-t-1}/(1+a^N)$. Dividing the two kernels by the squared oriented Pfaffian on this field gives
$$
 (P,\widehat\delta)/p_m^2=8\kappa B^4(f^2-b^2)(\kappa,1).
$$
Its action is less than $4\pi^2$. The [localized free-gap estimate](ward_flux_vacuum_matching.md) gives a singular floor $|m|/2$ eventually at this fixed mass.

For the second evaluation keep only electric plaquette angles $2\pi/N^2$ at time zero and $-2\pi/N^2$ at time $t+1$ in plane $(0,1)$. A periodic direction-one link has their temporal primitive as its angle. All other links are identity. The action is $2N^3(1-\cos(2\pi/N^2))$. The Wilson matrix differs from the free thermal matrix by at most $C/N^2$ in norm by the bounded shift stencil. Its singular floor is at least $|m|/2$ eventually. The four-leaf electric factors are $B/2$ at times $0,1$ and $-B/2$ at $t+1,t+2$. Their time autocorrelations $X_-,X_0,X_+$ at lags $t-1,t,t+1$ are $0,-B^2/(4N),-B^2/(2N)$.

At each lag the mass rows are $c_1=2X(b-f)$ and $c_2=-2X(b+f)$ with $b,f$ evaluated at that lag. The electric mixing rows are the centered differences of $c_2,c_1$ in that order and the supercurrent rows are their negatives. Substituting the forward arc values $(b/a,af)$ and the backward values $(ab,f/a)$ gives
$$
 (P,\widehat\delta)/p_m^2
    =\big(0,-4(a+a^{-1})bf\,X_0(X_+-X_-)\big).                         \tag{2}
$$
Both evaluations use the independent-history determinant. The two directions $(\kappa,1)$ and $(0,1)$ give $\max(|\kappa u+v|,|v|)\ge c_m>0$ on the unit circle. At both fields $|p_m|\ge(|m|/2)^{6V}$. Each displayed nonzero prefactor is bounded below in magnitude by $c_m e^{-C_m N}N^{-10}$ for large $N$. Thus every $F$ has $|F|\ge e^{-C_m V}$ at one of these pairs. Before averaging the two origins, at least one independently translated pair attains the same lower bound.

## Unrestricted Haar integral

The one-link degree of $F$ in fundamental quaternion coordinates is at most five. The two spin copies of the adjoint transport give degree four in every exterior minor and the separated clover leaves add at most one. This bound holds on singular fields and survives the complete contrast. [Link and source degree](running_stiffness_ward_cubature.md)

For a link polynomial $p$ of degree at most $D$ around any specified link $U_0$, use the quaternion chart
$$
 U=U_0\left(\frac{1-|z|^2}{1+|z|^2},\frac{2z}{1+|z|^2}\right),\qquad
 dU=\frac{4\,d^3z}{\pi^2(1+|z|^2)^3}.
$$
Then $(1+|z|^2)^D p(U)$ has total degree at most $2D$. On $[-r,r]^3$ its value at zero is bounded in modulus by $(2D+1)^6$ times its uniform mean absolute value. Indeed in each coordinate the reproducing kernel at zero for uniform probability on $[-1,1]$ is $\sum_{j=0,\;\mathrm{Legendre\ degrees}}^{2D}(2j+1)L_j(0)L_j(x)$ with $L_j(1)=1$. Orthogonality and $|L_j|\le1$ give the bound $(2D+1)^2$ per coordinate. For $0<r\le1$, scaling yields
$$
 \int_{z\in[-r,r]^3}|p(U)|\,dU\ \ge\
 \frac{32r^3}{\pi^2\,4^{D+3}(2D+1)^6}|p(U_0)|.                         \tag{3}
$$

Fix a spanning tree in each history. Haar invariance and gauge invariance leave $3V+1$ independent fundamental links per history. Gauge transform each chosen evaluation field into the same tree section. Apply (3) in all $6V+2$ free links by successive integration. Each chart link differs from its center by chord at most $2\sqrt3\,r$. Telescoping four unitary factors bounds the plaquette change by $8\sqrt3\,r$. Its defect is half the squared chord from identity, hence $E_i\le2 E_i(U_0)+1152Vr^2$ on the cubes, where $U_0$ here denotes the full center field. At $r=s^{-1/2}$ the Wilson weight on this region is at least $e^{-CV}$. This gives $M_F(s)\ge e^{-C_mV}s^{-9V-3}$. Absorb $s^{-3}$ into the volume exponential.

All singular values are at most nine, so every undivided two-source cofactor costs at most $9^{6V-1}$ times the external row norms. The spatial sums cost at most a polynomial in $N$. Thus $|F|\le e^{CV}$. The [pure Wilson pressure bounds (3)](single_history_ward_moments.md) give $|\log Z_{\rm g}(s)+(9/2)V\log s|\le CV$ at both stiffnesses. Applying the upper bound to both histories proves (1).

## The full bare mass cap

The constants in (1) and the action bound below can be chosen uniformly for $|m|\le1/2592$. Keep the pure-electric field of (2). To replace the factor $\kappa$ that vanishes at zero mass, use the [period-three spatial wave and its original spin traces](ward_gauge_poles.md), with amplitude $\varepsilon=N^{-2}$ and middle-pulse amplitude zero. The zero amplitude follows by continuity in equation (1) of that calculation. Use its symbols $a=5/2+m$, $c=(a^2+7/4)/(2a)$, $q=c-\sqrt{c^2-1}$, $y=q^{-1}-q$ and $d=2(a-c)$ in this paragraph. Throughout the compact cap $q$ lies in a compact subinterval of $(0,1)$ and $d$ has a positive minimum. Its thermal factors $V_t,V_{t+1},J_t,J_{t+1}$ are positive. In vacuum units the denominator is
$$
 \frac{\varepsilon^4}{8N}\,[V_tV_{t+1}+d^2J_tJ_{t+1}],
 \qquad V_\ell=\frac{q^\ell+q^{N-\ell}}{a(1+q^N)}.
$$
Hence it is at least $c_0\varepsilon^4 q_{\min}^{2t+1}/N$. The ratio of numerator to denominator lies between $d/2$ and $y^2/(2d)$, since it is $d/2$ times the quotient with $y^2$ in place of $d^2$ and $y^2=d^2+3$. These directions stay uniformly separated from the pure-electric one. In (2) the positive $bf=a^{N-2}/(1+a^N)^2$ in the original $a=1+m$ convention has a uniform lower bound $e^{-C N}$.

Both fields have all link chords from identity bounded by $C/N^2$. For the spatial wave the increments sum to zero in each period of three sites, so their periodic primitive has the same bound. Their total Wilson actions are bounded by a constant. The free thermal singular value at momentum $p$ satisfies
$$
 \sigma_m(p)^2\ge m^2+2(1+m)\omega(p)
                 \ge (1+m)|1-e^{ip_0}|^2 .
$$
The $N$ temporal phases are the roots of $z^N+1$, so their chord product from $1$ is exactly two. With six pairs per momentum this gives $p_m(I)\ge 2^{6N^3}(1+m)^{3V}$. The smallest free singular value is at least $c_0/N$ from the same inequality. The $C/N^2$ perturbation of the Wilson matrix reduces each singular value by at most half its value for sufficiently large $N$, uniformly in the cap. Mass continuation at flat links and then link continuation fixes positive orientation on both fields. In particular $p_m\ge 2^{-6V}p_m(I)$ there. These two evaluations give $|F|\ge e^{-C V}$ at one of the pairs, uniformly in $(m,u,v)$. Repeating (3) proves the stated cap-uniform bounds.

## Which fields contribute at the fixed endpoint

Under probability proportional to $|F|e^{-\beta(E_1+E_2)}$, either history satisfies
$$
 \Pr_{|F|}(E_i>AV/\beta)\le e^{(C_m-A/2)V}.                             \tag{4}
$$
Extract $e^{-AV/2}$ on that event and apply (1) at the two stiffnesses. The same upper bound holds for the integral of the absolute omitted mark divided by the original signed partition squared $Z_m^2$, using the [signed floor][floor] $Z_m\ge(1+m)^{6V} Z_{\rm g}(\beta)$. A union over either excluded history costs a factor two.

The [Wilson spectral-edge law](wilson_spectral_edge_count.md) therefore applies under the total variation of the complete contrast. Let $W=\operatorname{Re}D_0$ include all four spins, and let $N_{\sqrt{m^2+w}}$ count the singular values of $D_m$ up to $\sqrt{m^2+w}$ once per Majorana pair. For $w\downarrow0$ and $w\sqrt\beta\to\infty$, in either history,
$$
 \frac{\operatorname{rank}{\bf1}_{W\le w}}{Vw^2}\longrightarrow\frac{3}{2\pi^2},
 \qquad
 \frac{N_{\sqrt{m^2+w}}}{Vw^2}\longrightarrow\frac{3}{16\pi^2(1+m)^2}
$$
in probability and in mean, uniformly in the mass cap and in $(u,v)$. Choose $A>2C_m+2$ in (4). The deterministic law holds uniformly on $E_i\le AV/\beta$ and the scaled counts elsewhere are at most $12/w^2$.

Each strict eigenvalue sign of $H=\gamma_5D_m$ gives half the second coefficient, even for $m=0$. To see the uniformity, take the two full projections $P={\bf1}_{2(1+m)W\le w}$ and $Q={\bf1}_{H^2-m^2\le w}$ in this paragraph, with $n=\operatorname{rank}Q$. The [ungraded projection argument (4)](wilson_spectral_edge_count.md) gives $\|Q-P\|_{\rm HS}=o(\sqrt n)$ uniformly. Indeed the omitted rank below $H^2-m^2=0$ is $O(1+E_i)=o(n)$. For either full count, replacing $w$ by $xw$ for fixed $0<x\le1$ gives a rank fraction tending to $x^2$. Integrating these counts gives mean positive squared-energy excess $2w/3+o(w)$ on both subspaces, with the interacting excess measured above $m^2$ and the kinetic one by $2(1+m)W$. The donor's upper quadratic-form bound on the kinetic trial space costs $O(nw^2+w^2\sqrt{V E_i})=o(nw)$ in excess trace. Its leakage beyond $(1+\epsilon)w$ is therefore $o(n)$ for each fixed $\epsilon>0$, and the intervening annulus costs at most $[(1+\epsilon)^2-1+o(1)]n$. These bounds use only uniform upper and positive lower bounds on $1+m$.

The kinetic projection is spin scalar, so $\operatorname{Tr}(PH)=0$ by the spin traces of $\gamma_5$ and $\gamma_5\gamma_\mu$. The donor's upper square estimate gives $\operatorname{Tr}(PH^2)\le Cn(m^2+w)$ and $\operatorname{Tr}(QH^2)\le n(m^2+w)$. Using $QH=HQ$ and trace cyclicity,
$$
 |\operatorname{Tr}(QH)|\le
 \|Q-P\|_{\rm HS}\big(\|HQ\|_{\rm HS}+\|PH\|_{\rm HS}\big)
 =o(n\sqrt{m^2+w}).
$$
Apply the same bound at each fixed $xw$. On $\epsilon\le x=(\lambda^2-m^2)/w\le1$ recover the sign of an eigenvalue $\lambda$ from $\lambda/\sqrt{m^2+w}$ by multiplying by $\sqrt{(m^2+w)/(m^2+xw)}$. This positive multiplier is bounded by $\epsilon^{-1/2}$ and has derivative in $x$ bounded by $1/(2\epsilon^{3/2})$. Approximate it on a fixed partition by a step function. Each interval has signed first moment $o(n)$ in these units, while the total absolute first moment is at most $n$. Send the mesh to zero. All eigenvalues below the remaining cut, including zeros, together cost at most $(\epsilon^2+o(1))n$. Sending $\epsilon$ to zero proves the half counts. This argument only uses spin cancellation of the trace.

Put $d=|m|$. For an absolute $c>0$ and sufficiently large $N$, $E_i\le cd^2 V$ forces $\operatorname{rank}{\bf1}_{W\le d}\ge c Vd^2$. Use the translated unit tent packets in the kinetic count with side parameter $l=\lceil C_1/\sqrt d\rceil$. Their root-averaged energy at thermal momentum $p$ is at most $(\sqrt{\omega(p)}+C(l^{-1}+l\sqrt{E_i/V}))^2$ with $\omega(p)$ the sum of $1-\cos p_\mu$ over the four lattice axes. Choose $C_1$ large, then $c$ small. For $\omega(p)\le d/64$ the mean is at most $d/2$, so at least half the average norm squared lies in the spectral projection through $d$. The thermal grid contains at least $c Vd^2$ momenta in this range by counting a cube of side $c\sqrt d$ about zero. The sum of the full packet projections divided by $V$ is the identity. Restricting the momenta and tracing against the kinetic projection gives the rank bound. By (4), failure costs at most $e^{-c_m\beta V}$ eventually, both in total variation and in absolute signed-vacuum units.

At this fixed endpoint the necessary kinetic test for a Pfaffian crossing thus retains essentially the entire absolute Ward weight. The signed contribution on the retained fields remains to be estimated.

[Exact quaternion moments, spin traces and cap exponents](check_absolute_ward_contrast_pressure.py). Human operator Li Botao. OpenAI Codex calculation. Independent OpenAI Codex reviewer **scope_review** checked the gauge tree, source directions and pressure, and derived the mass-uniform split of both eigenvalue signs using the ungraded projection. OpenAI Codex reviewer **transfer_review** independently derived the fixed-mass kinetic test by translated trial fields.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[input]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/0d15ff0ba131b68b6a2e18f86a4c9bd35c9328d7
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Reservoir/Norm.lean#L17-L21
[su5]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
[floor]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/9942eea8a4cdf52620a997b54ae41ccb4e47ddd1/n1/research/cliff40_20261126/15/b08_tuning_existence_20261128/inputs/wilson_mass_normalization.md
