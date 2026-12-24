# The original retained body at growing widths

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap C14.2, C15, C17, C18.
Li Botao, operator. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Output [adjoint overlap](./). Input main **90c015a59f946cfc2851a9dc0c81e369915e52ae**.
Map 1.11.0 [ledger](../../milestones/ledger.json)
**07af087eb41a8178346ff6de3d4ce44caab6a7a1**,
[assessment](../../milestones/assessment.json)
**834493ba045fb3cce9bbf225aa5f0ca0dd3bdc36**.
All preceding repository inputs in this work use this main.

## 1. First missing estimate

[Adaptive lift (1)–(3)](adaptive_physical_block_lift.md),
blob **2df51b10acdcdfa1b69fa8c1b72b06ba11835766**,
bounds the inverse after adding means on rough cells.
The remaining determinant is a contraction and can vanish.
Estimating only the number of extra rows leaves a loss
exponential in volume. [Local pin comparison (1)](localized_pin_comparison.md),
blob **ede1928ab73b6b5d34694ee23eb671a7af759677**,
likewise keeps the added masses on the outgoing side.
[First-step resampling (3)](overlap_hard_correlations_masks_dec24.md),
blob **a0a828de9b989e9b0ce709f945a4270310693049**,
uses a uniform gap for the first body.

Test whether the exact retained body with **no** extra rows
pays for its own local mass insertions at an unbounded sequence
of widths. Require a bound per insertion independent of the
volume, width and mass down to zero, simultaneous rough face
estimates, and control of the original undivided joint source
coefficients in those same units. Check spatial separation of
open legs, including on histories with zero body.
The [obstruction register](../../milestones/obstructions.md)
distinguishes such bounds from a connected coefficient estimate
after gauge integration and from a comparison with the final
vacuum. Seek separate technical and scope review.

## 2. Original kernel

Use [the thermal sequence §1](overlap_joint_pressure_dec24.md),
blob **6e79b5c437c79eb0dc0531cd15abe14cde9ca97e**,
with its allowed $\xi$, periodic links and spatial spin,
antiperiodic temporal spin, and [the smooth product](gauge_weight.md),
blob **b48862a87ad76d1e70707bb647f582671a73238f**,
including probability Haar in $d\mu_\beta$. For $i\ge j\ge1$,
$$
 a=(32\cdot3^j)^{-1},\quad N=32\cdot3^i,\quad
 \beta=4/g^2=3\log(1/a)/\pi^2+\xi e^{-(32\cdot3^{2j})^8}.
$$
Use $b=3^k$, $1\le k\le j$, for the **intermediate** side
in fine sites, $V_b=(N/b)^4$. With the Hermitian Wilson
kernel $H$ and chirality $\Gamma$ the
[November half overlap, lines 14–64](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Lattice/Overlap.lean#L14-L64),
blob **87963f7dd352d0ef4ef29b075298251b2d95ad86**, has
$$
 D=(1+\Gamma\operatorname{sign}H)/2,\qquad
 D_m=m+(1-m)D,\qquad \operatorname{Re}D=D^\dagger D,\quad 0\le m\le1.
$$
Here $\operatorname{Re}$ of a matrix is its Hermitian part.
Use the original [charge and orientation §§1–2](measure_and_chiral.md),
blob **1fd51842e3580d4434ec28a75565c891257b1d13**.
$C$ pairs spin slots $(1,2)$ with entry $-1$ and $(3,4)$
with entry $+1$ in one-based order, separately for each
site and each of three real adjoint colors. Write $C'$ on
the retained sites. The fine exponent is $+\lambda^T C D_m\lambda/2$
with $\lambda=a^{3/2}\lambda_{\rm physical}$.

By [the iterated map §§1–3](uv20_exact_blocking.md),
blob **f1c9be16f985bef85869c7c86f04981537aa3ca4**,
$Q_b$ is the descending coisometry with entries $b^{-2}$
times the actual ordered adjoint transports, $C'Q_b=Q_b C$.
The gauge map takes the straight ordered products of length $b$.
For retained field $\chi_b$, the mean is $b^{-1/2}Q_b\lambda$
and the independent field covariance is $-c_b(C')^{-1}$. Thus
$$
 \begin{aligned}
 c_b&=(1-b^{-1})/2,\qquad t_b=(bc_b)^{-1}=2/(b-1),\\
 L_b&=D_m+t_b Q_b^TQ_b,\\
 K_b&=c_b^{6V_b}\exp\!\left[
 (\chi_b-b^{-1/2}Q_b\lambda)^T C'
 (\chi_b-b^{-1/2}Q_b\lambda)/(2c_b)\right].
 \end{aligned}                                                     \tag{1}
$$

## 3. Site and pair tests

Allow a fixed auxiliary diagonal $P\ge0$ constant on each
charge pair, independent of the links. For a set $M$ of fine
sites write $P_M$ for the projection on all twelve slots at
its sites. When the argument is a set of charge pairs, use
just the slots of those pairs. At this fixed $P$ put
$$
 \begin{aligned}
 A_M&=C(L_b+P+P_M),\qquad p_M=\operatorname{Pf}A_M,\qquad
 Z_M=\int p_M\,d\mu_\beta,\\
 \mathcal Z_M(\eta)&=\int d\lambda\,
       \exp(\lambda^T A_M\lambda/2+\eta^T\lambda).
 \end{aligned}                                                     \tag{2}
$$
The fine odd tags $\eta$ are on the left as in
[the first joint identity (5)](all_source_first_lift_envelope.md),
blob **00c51c9ee871d9667cdcf42cfedfa35d1a6a4d99**.
Use $P=0$, $M=\varnothing$ for the original body
$c_b^{6V_b}p_\varnothing$. Equation (2) has no inverse.
After all the $\chi_b$ integrations at these same parameters
the vacuum instead has density $\operatorname{Pf}(CD_m)$.

The pair masses preserve charge skewness and reality.
At positive $m$ the Hermitian part before multiplication by
$C$ is at least $m$. Deformation to the identity within these
conditions gives $p_M>0$, hence $p_M\ge0$ by continuity at
zero. At the identity links the thermal free symbol has no zero
(the only overlap zero requires every momentum zero), so the
integrals are positive even there at $m=0$ by a neighborhood.
As in [the pair expansion](localized_pin_dilution.md),
blob **8889c3c01007d67c1b1771dcb38e338783f20e14**,
the Pfaffian is multiaffine with nonnegative coefficients
in independent nonnegative pair masses. For any monomial,
set all other increments to zero, take the selected ones
equal to $v$, divide by $v$ to the degree and let $v$
increase to infinity. Thus adding further pairs increases
the body weakly. In (2) the full original field stays in
the integral even when some of the mass tests are present.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
