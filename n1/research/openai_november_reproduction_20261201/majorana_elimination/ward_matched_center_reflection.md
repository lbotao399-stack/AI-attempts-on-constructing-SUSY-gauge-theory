# Exact Ward numerator reversal after summing every center lift

Wilson–Majorana B08, [Issue 107][issue]. Li Botao, human operator. OpenAI Codex, derivation. Use the [matched local plaquette windows][windows] at input `bcc26dfa` and the [local Pfaffian trace estimate][log]. Both bare masses $m=-1/2,-1/2592$, the original centered currents, the antiperiodic gluino and both independent integrations are retained. The [November QCD marker][qcd] and [chiral marked reading][chiral] use a common vacuum for each family.

Let A and B denote the two previously constructed Cartan histories. Each has uniform magnetic flux in plane $(1,2)$ and four electric pulses in plane $(0,1)$ starting at $0,d,2d,t$, with $t=N/3$, $d=\lfloor t/3\rfloor$. The electric plaquette angles on a pulse are $\pm2\pi/N^2$. The signs in A are $(+,-,-,+)$ and in B are $(+,+,-,-)$. For definiteness choose pulse width $k=\lfloor d/2\rfloor$. For every admitted period, $1\le k\le d-2$. Integrate each orbit over translations, all four Cartan holonomies and **all** fundamental link-center lifts, with the original Wilson and Majorana weights. Let $Z_A,Z_B$ be the resulting one-history vacua and $P_A,P_B$ the corresponding original undivided two-history numerators. Then
$$
 \frac{P_B}{Z_B^2}=-\frac{P_A}{Z_A^2},\qquad
 \frac{Z_B}{Z_A}=1+O_m(e^{-c_m N}),\qquad P_A>0>P_B .                \tag{1}
$$
The exact sign reversal in the first equality holds at each required cutoff. The second estimate is asymptotic at a fixed bare mass.

**Center signs and spin.** At a fixed translation the two representatives have the same fundamental half-trace on each individual plaquette, since $\cos\theta=\cos(-\theta)$. Their conditional distribution of the link-center signs is therefore identical, including at finite stiffness. Multiplying by center signs preserves the adjoint Wilson operator. All marked clovers still select neutral colour. Each clover component is a weighted sum of the four *unoriented plaquette signs*, with weights equal to its four underlying oriented Cartan sines; these need not agree at a pulse endpoint.

Reflect the center variables in spatial coordinate two while holding the Cartan background fixed. The conditional distribution is invariant since the half-trace weights are spatially constant. The four leaves of either nonzero clover permute under this reflection, with each original temporal weight at its proper time. The scalar coefficients of both fixed spin blades thus transform by reflecting their spatial arguments. In spin space conjugation by $\gamma_0\gamma_1\gamma_3$ implements the sign flip of $\gamma_2$ alone. The free neutral propagator is equivariant; both original trace projections, identity and $\gamma_0$, commute with this operation. The electric blades $\gamma_0\gamma_1$ and $\gamma_1$ are invariant; the magnetic blades $\gamma_1\gamma_2$ and $\gamma_0\gamma_1\gamma_2$ change sign. Taking the center average and spatial sum therefore kills every mixed electric–magnetic reading, in either order, on each of the three lags. This uses a change of **center integration variables**; reflecting the magnetic Cartan background is unnecessary.

At those lags the only electric–electric clover product comes from the first pulse at the origin end and the fourth at the sink end, by the [cyclic overlap proof][windows]. Its sign reverses between A and B for every surviving pair of leaves and every given center assignment. The magnetic–magnetic reading is unchanged. This applies at all torons: their nonnegative vacuum multiplies the same neutral contraction even at a charged zero, by factorization. After the center and toron averages let $\tau$ be the normalized mixing column in A and $s^{\rm mag}$ the magnetic part of its normalized centered supercurrent column. Since the original electric part of $S_0$ is $-T_0$, the two pairs of normalized columns are exactly
$$
 (\tau_A,s_A)=(\tau,s^{\rm mag}-\tau),\qquad
 (\tau_B,s_B)=(-\tau,s^{\rm mag}+\tau).
$$
Taking each determinant only after the two independent averages gives the first equality of (1). The sign $P_A>0$ follows from the previously reviewed center-error bound on the explicit positive original orbit numerator at these masses. For the denominator, a product of the central electric reading with its centered derivative can survive; a separate exact reversal of the denominators is not required here.

**The vacuum comparison.** Every ordered temporal window of length at most $d-k+1$ occurs with identical multiplicity in the two electric profiles. The complete constant magnetic field is the same. For the $j$th term of the Wilson logarithm series the single-site trace depends only on the links in a cube of radius $2j+2$. On a contractible cube the Cartan phases are determined up to gauge by its plaquettes, and the thermal seam and all flat torons are local changes of frame. The summed traces are thus *identical* for both profiles through order $\lfloor(d-k-8)/8\rfloor$, once positive. This order grows linearly with $N$. The common bound $q_m<1$ from the [fixed-mass localization proof][log] gives absolute log-Pfaffian difference at most $C_m N^4 q_m^{\lfloor(d-k-8)/8\rfloor}$ uniformly over the torons for large $N$. The center partition multiplier agrees exactly on paired profiles. Integration gives the vacuum ratio in (1). In particular the **raw** ratio $P_B/P_A$ is $-1+O_m(e^{-c_m N})$.

**Independent draws from the common prior.** Set $Z(w)=wZ_A+(1-w)Z_B$ for prior weight $w\in[0,1]$ on A. The normalized mixing column of the mixture is $r\tau$, and its normalized supercurrent column is $s^{\rm mag}-r\tau$, where
$$
 r=\frac{wZ_A-(1-w)Z_B}{Z(w)},\qquad
 \frac{P(w)}{Z(w)^2}=r\,\frac{P_A}{Z_A^2}.
$$
This determinant has exactly one simple zero as a function of $w$ at each admitted cutoff. At
$$
 w=\frac{Z_B}{Z_A+Z_B}=\frac12+O_m(e^{-c_m N})
$$
both components of the complete mixing column vanish, so both $P(w)$ and $\widehat\delta(w)$ vanish exactly. At the equal prior the normalized numerator is exponentially suppressed relative to the signed A numerator. The normalized denominator has the same upper suppression relative to the original orbit scale $B^4 a^{2t-2}$, with $B=2\sin(2\pi/N^2)$ and $a=1+m$, by the bounded original rows and the factor $r$. The common zero is a singular mass reading on these specified gauge priors. The unrestricted Wilson measure still needs its own numerator sign and denominator estimate.

Distinct internal OpenAI Codex reviewer `scope_review` checked the spatial reflection of the full center law, the original spin projections, the local logarithm window and the exact common zero. [Exact replay](check_matched_center_reflection.py) checks unoriented plaquette-leaf permutations, surviving Clifford traces, pulse support and the independently weighted rows.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/107
[windows]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/bcc26dfacdebca15e26fa7096a16a39ad22b9b8f/n1/research/openai_november_reproduction_20261201/majorana_elimination/ward_matched_local_windows.md
[log]: ward_flux_vacuum_matching.md
[qcd]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/Massive/Target/Calibration.lean#L167-L171
[chiral]: https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Roll.lean#L70-L77
