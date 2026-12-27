# Independent review of the unmarked regular interaction

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, E07.2, 27 December 2026 UTC.

**Accept [Regular (1)–(4)](overlap_channel_regular_dec27.md) under
the cited analytic inputs** at **6a782d9d2ddb8c8780c3bfab19f2e1cb13a19ca1**,
blob **6393df347b18e59c4a1f82137f14bf22df8dbb6d**.
I verified its six local pins both there and at the input
**8650434429aefe368c251089f4e588d76568c45c**. Only Regular was added.
The November PDF has the cited blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
I also checked [Normalization §§1–3](overlap_order_normalization_dec26.md)
**6b5b14e9c0e6589d5c0e25181db3a5b9460f3299** and
[Startup (1)–(2)](overlap_occupied_startup_dec24.md)
**71c4234fcddd2237c65bbe7ace0651e1700e4e4d**.

## The actual input

[Common (1)–(2), §3](overlap_schedule_common_dec26.md) uses the
original bare coupling at the common microscopic spacing.
The increasing calculation has terminal displacement less than
$r_0/40$ in its own reference band. Thus the actual trajectory
lies inside [Step §4](overlap_schedule_step_dec26.md).
All estimates below use its unmarked coefficients. The physical
integral keeps periodic SU(2) links, four antiperiodic spin axes,
massless adjoint Majorana half-overlap, fixed collar, orientation,
positive exponent, zero angle, trivial imposed center, full
saturations and the single denominator.

For the incoming index $j=J_{s+1}$ and ratio $L=L(j)$, reserve
the two possible outgoing orders $J_s=j,j-1$ before the ratio.
The input derivative and moment orders dominate $R_s=J_s+1$
and $P_s=J_s-2$. Use the incoming slot weight $h_{s+1}$ at
both ends and decrease to $h_s$ only after the adjustments.
Step (1) allows this throughout a ramp. In particular this
decrease inserts no product of wave factors.

Let $y=x_{s+1}$ be the incoming reference, $g=y^{-1/2}$,
$S_s=\exp((\log\log x_s)^2)$ and $b_s=\lceil(\log x_s)^2\rceil$.
For $u=\log\log x_s$, the logarithm of the window polynomial
in Regular (2) is bounded by $C(1+u)^{11/10}$ under Step (3).
The logarithm of the full step polynomial $p_s$ is at most
$(1+u)^3$. The first is below $u^2/64$ after delay. The second
is below any prescribed positive multiple of $\log y$.
Both $c'_j b_s$ and $c'_j S_s^2/(1+b_{s+1})^{C'_j}$ then dominate
$C'_j\log y+\log p_s$, since Step (3) bounds the reciprocal rates
too. These tests enter finite lists at the coarser endpoint of
each new plateau. Common (4) allows every required extension.

## One step before adjustment

At zero wave take $\eta=\|E_{s+1}\|$ in
[Integration §§1, 4–6](overlap_order_integration_dec26.md).
The original bounds already put both arrays in the allowed balls.
The single inherited term is linear. After counting $L^4$ roots
the short scalar and transported pair respectively cost
$$
 L^4 L^{-5}=L^{-1},\qquad L^4 L^{-3}L^{-2}=L^{-1}.
$$
The scalar noise estimate requires at most six derivatives through
output order four. Higher orders use the actual argument.
The projected pair at displacement $r\le L$ costs $C_jr^2/L$.
For $r>L$,
$$
 L(1+r/L)^{P_s}+L+r
 \le (2^{P_s}+2)L^{-1}(1+r)^{P_s}.
$$
This spends only the available moment. Four open slots already
give $L^4L^{-6}=L^{-2}$. The contracted pair has
$L^4 L^{-j-3}=L^{1-j}$. Long covers pay the root count from
their spare exponential. Step §2 delays the remaining weak
errors multiplying $\eta$ below $L^{-j-2}$.

The other terms containing an incoming regular array cost
$p_sg\eta$ by the distinguished occurrence in Integration §4.
The exceptional terms have a forced seed. For the fresh terms
Step (6) and Normalization (1) keep the unscaled covariance
coefficient free of $S_{s+1}$ at order $g^2$. For the retained
powers $r=-1,0,1$ the chart remainders satisfy
$$
 y^r t_s^{3+2r}
 =g^3 (y/x_s)^{(3+2r)/2} S_s^{3+2r}
$$
with $t_s=S_s/\sqrt{x_s}$. This proves the separation of the
two fresh terms in Regular (3) also at a change of order.

## Wave, scalar and top

Let $F(z)$ be the regular output before the short subtractions.
The full wave reading vanishes at the chosen $z_s$. Step (7)
has derivative reading within $1/32$ of $-1$, and the remainder
in reading units costs at most $|z_s|/32$. Hence
$$
 \tfrac{15}{16} h_{s+1}^2|z_s|\le C_w\|F(0)\|_A .
$$
For each reserved exponent $A$ used at a reading the cutoff
$m=\lceil L(J_s)^{1/3}\rceil$ obeys $Am\le L(J_s)$. Both mesh
frequencies $q$ at that output satisfy
$e^{Am}(q+e^{-Am})\le2$. Thus the two copies of
[Wave §3](overlap_occupied_wave_dec24.md) and the sine adjustment
of [Reset §§2–3](overlap_occupied_reset_dec24.md) cost pre-ratio
constants times the respective incoming norms. For the sine
test use the remaining reserved exponent called $A_1$ in Reset.

The clover costs $t_s^{-2}$ times the adjusted size. The classical
difference restores $t_s^2$, and its higher rows carry an extra
$t_s$ to pay their fixed-ratio constants. The coupling shift
is $-d_{\rm loc}+d_q=-\Delta_s$. For a short constant the
attachment is $-(1-\chi_i)c_i$. Preliminary hits may use the
original size $w_s=gt_s$, since $w_s/t_s^2=\sqrt{x_s/y}/S_s$
pays the window polynomial. The forced mergers retain their
exponential gain, giving the claimed value bound on $K_s$.

At the top the three regular powers after multiplying by $w_N$
are exactly
$$
 x_N^{-3/2} S_N^5,\qquad
 x_N^{-1/2} S_N^3 e^{-c'_j b_N},\qquad x_N^{-2} S_N^4 .
$$
The continued reference cancels. Startup (2) and Integration §2
pay the exceptional hit. For the recursion the inherited coefficient
in Regular (4) is at most $1/4$ by [Breaking (1)](overlap_schedule_breaking_dec26.md)
and delay. The two fresh terms divided by $S_s^{1/32}/x_s$
are bounded by $S_s^{-1/64}+p_s g S_s^{-1/32}\le1/2$ after delay.
The envelope decreases with $x_s$, so the total at each new step
is at most $3/4$ of the outgoing envelope. This proves (1).

I ran 1,716 exact order and displacement comparisons, eight symbolic
identities and 58 rational induction steps with Python 3.13.2 and
SymPy 1.14.0. These finite checks supplement the estimates.
The result concerns the unmarked residual arrays, wave and weighted
coupling change. The extracted number and classical action lie
outside this norm. I draw no conclusion about marked insertions
or accumulated errors across an unbounded interval.

Signed by **OpenAI Codex GPT-6**, independent internal reviewer
**/root/curl_review** under Li Botao. Same-family AI review,
without cross-family, human referee, formal verification or scoring
authority.
