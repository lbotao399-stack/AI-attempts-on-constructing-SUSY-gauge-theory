# The chiral change of variables and its mass terms

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
task overlap-adjoint-20261205, D01.2 and XuGap U03, U08–U09 and U12.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 29 December 2026 UTC.
[Input main](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/3440473a3b3fde16615456e17d7ae9a1840252b9).

## 1. The index counts the mass insertions too

Take [Calibration §§1–5](calibration.md), including the
fixed reference units. Write $\Gamma$ for chirality and
$\nu=\operatorname{Tr}\Gamma(1-D)$ for the index in
[Words (5)](../overlap_adjoint_20261205/overlap_occupied_words_dec24.md).
Use the unscaled centered letters $X$ of that note, in
source order. A physical centered source has one factor
$\sqrt{1-m}$ per letter. To recover a raw word put back
the entire exponential with matrix $C^{-1}$ according to
[Action (1)–(3)](../overlap_adjoint_20261205/overlap_charged_action_dec25.md).
In particular every ordered subword left by a contact is
an actual subword of this formula.

Write $B_\pm$ for the two signed sums in Action (2),
including the minus on the minus pair. Put
$$
 M=m(B_++B_-),\qquad
 M(u)=m(e^{2u}B_++e^{-2u}B_-).
$$
Only the inserted operator is varied. All exterior
dilations are held at the physical $m$, and the other
coefficients are initially held fixed. For a link-dependent
monomial $W$ in $X$ of **integer** charge $q$ define
$[W]_u=\langle\Omega_+,W e^{M(u)}\Psi\rangle$ at fixed
links. The coefficient with $k_+$ plus pairs and $k_-$
minus pairs in this finite exponential vanishes unless
$$
             q+2k_+-2k_-=\nu .
$$
This follows directly by counting particles in Words (5),
even when the massless vacuum vanishes. Hence
$$
 [W]_u=e^{u(\nu-q)}[W]_0,\qquad
 [1]_u=e^{u\nu}p_m .                                               \tag{1}
$$
In this note subscript zero on a bracket means **no
twist** at the actual mass. For a finite sum use (1)
term by term. These statements precede every use of
positivity. The index belongs to $4\mathbb Z$ by
[AP Common §2(Q)](../overlap_adjoint_20261205/overlap_antiperiodic_common_dec25.md).
In particular a mass label carries two units modulo four.
The anomaly coefficient is unchanged.

Here are two versions of the resulting change of variables.
For the finite generator $R X_\pm=(\pm i) X_\pm$ write
$\omega_m$ for the true normalized integral. Then
$$
 \begin{aligned}
 \omega_m(RW)-\omega_m(W)
 &=\omega_m\big((e^{-2M}-1)W\big)\\
 &=-2m\int_0^1\omega_m\big((B_++B_-)
                    e^{-2tM} W\big)\,dt .                         \tag{2}
 \end{aligned}
$$
Indeed $u=-i\pi/2$ gives (2) by (1), without changing
the vacuum. There is only the **one** divisor at $m$,
also inside the integral over $t$. This is the full
breaking of the group of order four, with no linearization
of a volume-dependent exponential. For a full phase
$u=i\vartheta/4$, (1) is the exact law at angle
$\vartheta$, with the rotated mass and the rotated
letters. In particular under a simultaneous compensating
rotation of the mass the angle acts just on the letters.
The same counting on a fixed center background retains
its index congruence. No division on that background or
in a sector of zero vacuum is used. The physical law
has trivial center background and zero angle.

## 2. An infinitesimal identity for the original Majorana field

The infinitesimal change on the bare field is
$G=\Gamma(1-D)$, suppressing the infinitesimal parameter.
By [Measure §7](../overlap_adjoint_20261205/measure_and_chiral.md)
the Berezin contribution is $-\nu$ and the exponent
insertion is exactly
$$
             A_m=m\lambda^TC(1-D)\Gamma(1-D)\lambda .              \tag{3}
$$
Take the corresponding derivation $\delta_G$ on raw
letters, with the centering contacts held fixed. Both
factors $1-D$ in (3) are essential. For a centered
word use the inverse substitution of Action §1 to
interpret $\delta_G$ and (3), also in mixtures of raw
and centered slots.

Let $\Omega(u)$ denote integration with $M(u)$ and
division by its own vacuum. On unvaried coefficients write
$\partial\omega_m(W)=\left.\frac d{du}\Omega(u)(W)\right|_0$.
For every $m>0$,
$$
 \begin{aligned}
 \partial\omega_m(W)
   &=\omega_m(\nu W)-\omega_m(QW),\\
 (1-m)\omega_m(\delta_G W)&=\omega_m(QW),\\
 \boxed{\quad\omega_m(A_m W)
   =\partial\omega_m(W)-\frac m{1-m}\omega_m(QW).\quad}            \tag{4}
 \end{aligned}
$$
Here $Q$ multiplies each centered monomial, after restoring
any contacts, by its integer charge. The first identity
uses (1) and $\omega_m(\nu)=0$. Indeed a reflection
permutes the gauge configurations, preserves the action,
collar and positive Pfaffian and exchanges the two
chiralities. Equivalently the reflection exchanges the
two zero mode counts in the block formula of Words §2,
and leaves [Source (2)](../mass_gap_d01_vanishing_sea_mass_20261229/source.md)
unchanged. The seam signs on the reflected AP axis are
their own inverses. Auxiliary probability factors integrate
to one in this vacuum assertion.

For the second identity work at fixed links. Set
$K=(1-D)D_m^{-1}$. The variation of the raw two-source
matrix in the source legs is
$$
 G D_m^{-1} C^{-1}+D_m^{-1} C^{-1}G^T
              =(\Gamma K+K\Gamma)C^{-1}.
$$
This uses $D^TC=CD$, $\Gamma^TC=C\Gamma$.
The physical centered matrix is $(1-m)K C^{-1}$,
so applying $Q$ to it gives $1-m$ times the display.
The subtracted unit contact is fixed. A Pfaffian is a
signed sum of products with each leg used once. The
Leibniz rule proves the identity on every ordered word,
also with repeated rows and with scalar dilations removed.
Finally $0=\omega_m(\delta_G W+A_m W-\nu W)$ by
Berezin change of variables. This proves (4).
In particular estimating a phase derivative of the
**normalized** functional suffices. Neither an estimate
of the absolute index nor setting the Jacobian equal to
one would justify (4).

## 3. The derivative is small on the physical insertion list

Use [Analytic (1)–(5)](../mass_gap_d01_vanishing_sea_mass_20261229/analytic.md)
at fixed held level $s$ on a fixed terminal plateau
of the shifted calculation of
[Division §§1–3](../overlap_adjoint_20261205/KineticTransport/division.md).
The displacement, waves and probability laws are held
at their actual fitted values while differentiating
the chiral masses. The comparison in this estimate
is with zero mass at the **same** displacement.
Those estimates hold with two independent complex
coefficients $z_\pm$ in place of $z$, for
$|z_\pm|\le 2\rho$. To check this, in the square-zero
calculation assign one of the two signs at each occurrence.
The degree-one estimate of Probe used there is separate
for each signed placement. With the sum of their
majorants one may increase $P_N^0$ by a factor two.
No scalar of degree one is possible. For higher degrees
sum over the signs within each input of the multilinear
majorant. The Cauchy product and (2) of Analytic are
unchanged with this enlarged $h_j$. Every new scalar is
extracted with its full mask compensation. Absolute
Taylor sums give (3)–(4) there, and the empty entry
again gives the normalized vector estimate of (5),
now on the bidisk. This last step for the pushforward
uses only the massless unmarked norm and division by
the compensated vacuum, without a complex positivity
claim. The exponential removed from the vacuum can
depend on **both** variables.

Take $z_\pm=\rho e^{\pm2u}$ for $|u|\le 1/4$ and
apply Cauchy to this vector estimate after the fine
integration. For all bounded tests of the retained data,
with their whole output vector and all lower draws, the
derivative of the normalized difference from reference
is bounded in variation by $4P_N\rho$. At a fixed common
start $t\le s$ apply the actual contact and physical
operators of [Refitted selection §1](../overlap_adjoint_20261205/KineticTransport/selection.md)
on that vector. Their norms at fixed lists and levels
are bounded on each fixed box of profiles by that section.
This includes the reference scalar correction. They use
only data from $s$ down. A retained word of integer
charge $q$ pulls back to the same charge, since the
linear rows preserve chirality. To apply $Q$ to these
operators, first expand at the held level in the whole
exterior basis, retaining the physical contact polynomial.
Each monomial has charge of absolute value at most the
number of its letters. Equivalently use the bounded
charge multiplier on the output. No claim is made
that a subtraction commutes with every continuous
rotation. The constants can depend on $s,t$.
Equation (4) now gives
$$
 |\omega_m(A_m W)|+|\partial\omega_m(W)|
        \le C_{s,t,d,W} P_N\rho .                                  \tag{5}
$$
The estimate holds on all physical sublists, including
the multiple-label terms and derivatives, before any
external tests are specialized. It includes translations
and repeated arguments at the prescribed physical start.
Tests bounded on the retained data may multiply these
readings **after** pushforward. In particular macroscopically
separated observables need no isolated-index estimate.

The analogous derivative statement for the original
microscopic current and pair experiments uses the two
charged directions in
[Transport (4)–(5)](../overlap_adjoint_20261205/overlap_charged_transport_dec25.md).
A bare direction $b_n e_\pm$ is the image of a uniformly
bounded reference vector by (5) there and the definition
of $b_n$. Use [Ball §§1–4](../overlap_adjoint_20261205/overlap_charged_ball_dec25.md)
with those two independent names. Charge two modulo four
again precludes a single scalar and the same bounds apply
with an absolute sum over the two names. Restore the
pure vacuum only by cancellation. On the resulting fixed
bidisk in $m_\pm/b_n$, the renormalized source series on
a smaller source box, with the mixed jets of Ball (3),
has a bound $C_{d,K}$ independent of $n$. Consequently
its varying part and its phase derivative are bounded by
$C_{d,K}(1+n)\rho$. A bare conversion costing $E_N$
on finitely many reference directions still gives a
vanishing bound. When a contact subtraction depends on
the two masses the derivative here includes the derivative
of that subtraction. This is the insertion with its
coincident contacts. On separated single currents with
no common jet it is the unsubtracted derivative, as in
Calibration §3. In the delayed physical prescription of
(5) the reference operators themselves do not vary.

## 4. The measured list and the remnant symmetry

We give explicitly the breaking estimate for the quantum
identity used in [AP Common §2(Q)](../overlap_adjoint_20261205/overlap_antiperiodic_common_dec25.md).
Use the fixed list of
[Fixed limit §1](../overlap_adjoint_20261205/overlap_joint_schedule_limits_dec26.md).
In a raw or equation word first form the full corrected
contact polynomial of [Paths §§2–3](../mass_gap_d01_vanishing_sea_mass_20261229/paths.md).
The rotation of a **centered** word is applied to the
surviving $X$ slots. Keep the other coefficients of this
polynomial, including births, as contacts. This prescribes
the corresponding triangular action in raw coordinates.
For example the action on two raw slots rotates the
centered pair and adds back the original unit contact.
Treating two equal chiral raw letters, including their
unit contact, as an eigenvector of $R$ would be incorrect.

At fixed levels apply (2) to the centered pieces. For
any fixed test budget and degree, in the variation norm
on measured arguments and lower data,
$$
 \left\|2m\int_0^1\omega_m\big((B_++B_-)
                     e^{-2tM}W\big)\,dt\right\|
 \le C_{s,t_0,d,W}\,y^{-1/60} ,                                    \tag{6}
$$
where $t_0$ denotes the common physical start. To see
this, the two readings on the left of (2) have the same
comparison at zero mass with the **same** centered action.
Indeed in Paths §3 any term using an elementary centered
row has rapid error. A rotation preserves this estimate
by first splitting the row into its two chiralities.
Incidences acting on the whole output have the rapid
bound there also after rotation. On that output the
rotation is a diagonal isometry. Moving an exterior
incidence across it only rotates its row, with the
separate chiral estimates of Local (4) and Links §3
in that packet. The other contacts are unchanged.
Hence the two reductions have the same contact factor
times respectively the rotated and unrotated retained
vector. Apply [Refitted selection §3](../overlap_adjoint_20261205/KineticTransport/selection.md)
to those two vectors. Its additional
$P_N(\rho+|\lambda|+a^{4/5})$ is absorbed by
$y^{-1/60}$ on this plateau. At reference the two answers agree
exactly, since each pulled-back centered word has charge
zero modulo four whenever its vacuum coefficient is
nonzero. The two errors sum to (6). This argument bounds
the **integrated insertion** in (2). It does not put
absolute values inside its mass interpolation, where
individual terms can have an extensive vacuum factor.

The identification of the charge of a renormalized label
uses [Schedule charge §§2–4](../overlap_adjoint_20261205/overlap_schedule_charge_equivariance_dec27.md)
on the reference operators. It is the complete filtered
subtraction, with its lower readings, that intertwines the
quarter turn. Higher-degree changes by four are allowed.
Consequently for a centered eigenword of charge $q$
the left side of (6) is
$|i^q-1|\,\|\omega_m(W)\|$. A word of forbidden charge
thus tends to zero, including in mixtures with the
permitted measured data. The two additional items of
(Q), concerning the three Ward entries and the signed
local mass at **every** scale, have the explicit
estimates [Calibration (3)–(4)](calibration.md).
Include (5)–(6) in the finite list of onsets when
sending the held levels up. They vanish in the stated
order of limits. On the positive law the exact finite
identities are (1), (2) and (4), with the indicated
breaking terms. The massless selection rule on the
limits follows without postulating a continuous
nonanomalous symmetry.

## 5. Angles and scope

For the physical products at fixed held levels, the
argument of §3 applies on the full circles
$m_\pm=m e^{\pm i\vartheta/2}$. The compensated
denominator is within $P_N\rho$ of one and the removed
factor is nonzero. Formula (1) therefore also permits
the **fixed** mass with a vacuum angle, divided by its
own vacuum at that angle, in the comparison of physical
products. Rotate each centered component before the
comparison, with the corresponding change of the
counterterms in
[Axial §§1–4](../overlap_adjoint_20261205/overlap_schedule_axial_anomaly_dec27.md).
Indeed (1) gives $e^{u\nu}[W]_0=[e^{uQ}W]_u$.
The surviving limit has precisely the phases and
prescription there, uniformly on the compact angle
circle for each fixed list. The symmetry of order four,
the index congruence and the rotated anomaly law are
compatible with the same vacuum choice. The physical
trajectory itself has $\vartheta=0$.

We use (5) for the infinitesimal insertion in the
physical products and on retained data, and (6) for
the full measured version of the order-four law. We
make no uniform bound on $\int|\nu|$ under fine-link
variation, on a separate unrenormalized mixed contact,
or on a phase derivative tested against arbitrary
microscopic link functions. None of these stronger
estimates is the chiral hypothesis of AP Common (Q).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
