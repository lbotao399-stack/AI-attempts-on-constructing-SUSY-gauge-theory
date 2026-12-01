# B08 source budget for the central core, outer annulus and transverse strip

**Scope.** The actual unnormalized six two-clover Ward numerators in the fixed $N=42$ central charts, with the original signed Pfaffian cofactor and $N^{q_i}/g^2$ scaling. This is an absolute bound relative to the same leading **Gaussian mass units**, not a signed channel slope or an error relative to the leading Ward signal. It extends the [named-annulus action swap](ward_central_source_weighted_action_swap.md) by bounding actual integrands in the three central pieces omitted from that swap. No new denominator hypothesis is imposed.

Use the [pinned original PR81 cone and spin-channel definitions](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43e9be571916c970549ea327bff3f362dd98b2b1/n1/research/wilson_compact_ward_root/README.md#L3-L51), [actual action estimate](ward_central_action_remainder.md), [central Haar model](ward_rooted_haar_density.md), and [full insertion envelope](ward_central_six_channel_insertion_remainder.md). The comparisons below retain the complete shifted sink. The gauge variables remain those of actual compact links, not a new source or measure.

## Full tiny central chart includes the core

Let $R_c=10^{-11}$, $r_*=R_c/4$, and $0<g\le r_*^2$. Work on the actual rooted longest-row chart with combined link coefficients $\max_e|A_\mu+Y_e|\le R_c$. Taking means gives $r\le R_c$, $\|Y\|_\infty\le2R_c$, and $r+\|Y\|_\infty\le\bar R=3R_c$. The Haar input is the stated central cap
$$
 dU\ \le\ J(\vartheta)r^5\,dr\,d^6Z\,d^dY\,d\vartheta,\qquad
 d=9(V-1),\quad V=N^4,
$$
where $\vartheta$ denotes the same angle/longitudinal variables as in PR81. The bound is made per covered chart and per fixed $\vartheta$; a supplied joint cap may be used and then integrated or summed. It does not estimate unknown multiplicity of a different chart family.

For $r>0$ let $Y=gy$, $Z=(g/r)v$, $q=g/r^2$, $x=\|v\|^2$. The exact longest-row domain gives $u_i^2+q^2|v_i|^2\le1$, hence $q^2x\le3$. The constant energy lower bound remains valid even in the core where $q\ge1$: the entire additional $q^2Q$ term is nonnegative. Combining $(1-r^2/6)(V/2)P$ with the actual transverse Taylor cost $(24r+8\|Y\|_\infty)\|Y\|^2$ yields
$$
 S_W/g^2\ge\lambda E_0,\qquad
 E_0=\tfrac V2P+\tfrac12\langle y,H_0y\rangle,\qquad
 \lambda=1-8820R_c.
$$
Indeed $H_0\succeq4/441$, so the relative transverse loss is at most $(24+16)R_c\,441/2$. This checks the **full** central chart with a new explicit $\lambda$ rather than extrapolating the restricted-annulus $1-1764R_c$. The true Gaussian mass at $\lambda E_0$ relative to the same-$\vartheta$ mass $Z_G(\vartheta)$ at $E_0$ is $\lambda^{-(d+6)/2}<4$: its logarithm is at most $(d+6)(1-\lambda)/(2\lambda)<5/4$, and $e^{5/4}<4$.

## Actual source rows using local plaquette rank

At the central reference $\xi$, the real thermal gap is $>1/21$. On the whole named chart the eight-hop variation is at most $8R_c$, and the [central vacuum bound](ward_actual_central_constants.md#2-explicit-central-vacuum-pfaffian-variation-in-the-actual-links) gives $|\log(P_m(U)/P_m(\xi))|\le169848VR_c^2$. Thus the original actual two-source cofactor is bounded by
$$
 \left\|\mathcal C(U,m)\right\|
 \le \frac{\exp(169848VR_c^2)}{1/21-8R_c}P_m(\xi)
 <22P_m(\xi)
 \quad (|m|\le1/2592).
$$
All signs on these tiny charts preserve the calibrated positive orientation; the following error estimate takes absolute values regardless.

For any $p$ chosen clover planes at one site, denote by $L_p$ their linearized $y$-curl, by $C_{p,q}$ the constant commutator contribution divided by $g$, and by $F_p$ their original compact clover. Exact cone orthogonality gives $\|C_{p,q}\|^2\le P+q^2Q\le5x$ **also in the core**, since $Q\le x^2/3$ and $q^2x\le3$. This is the use of the actual longest-row cut rather than applying the annular $q\le1$ in the core.

The leafwise proof applies with the error for a plane using only links in that plane's four clover leaves, at most sixteen link slots. Thus per plane $|F-F_0|/g\le8\bar R(\sqrt{x}+\max_{\rm local}|y_e|)$. Apply $|a+b|^2\le(1+\bar R)|a|^2+(1+1/\bar R)|b|^2$ and the two-square bound to $F_0/g=L_py+C_{p,q}$. It gives the following nonnegative extension of the source envelope off the actual domain:
$$
 \left|F_p/g\right|^2\le(1+\bar R)(2\|L_py\|^2+10x)
  +128(\bar R+\bar R^2)\left[p x+\sum_{\text{local slots}}|y_e|^2\right].
 \tag{1}
$$
The right side is defined for all $v,y$; the inequality to actual $F_p$ is only asserted on the actual chart/domain.

Let $h=\lambda(4/441)$ and let $T=\frac{9N^2}{16\lambda}\sum_{j=1}^{21}(64j+16/j)$ bound the actual Gaussian $\operatorname{Tr}(\lambda H_0)^{-1}$. By the curl isometry $d_1H_0^{-1/2}$ and four-leaf extraction row norm $1/2$, set $L_p^*=3p/(4\lambda)$ as the upper bound on $\mathbb E\|L_py\|^2$. There are at most $48p$ local color slots in the error term, giving $\mathbb E\sum |y_e|^2\le48p/h$. With $X=6/(\lambda V)$, the independent Gaussian mean and the mean times $\|y\|^2$ of the right-hand side in (1) are bounded by
$$
\begin{aligned}
 A_p&=(1+\bar R)(2L_p^*+10X)
        +128(\bar R+\bar R^2)p(X+48/h),\\
 B_p&=(1+\bar R)[2L_p^*(T+2/h)+10XT]\\
    &\quad+128(\bar R+\bar R^2)p[XT+(48/h)(T+2/h)] .
\end{aligned}
$$
The extra mixed second-moment factor is the same Wick inequality $\mathbb E[(z^TAz)(z^TCz)]=\operatorname{Tr}A\operatorname{Tr}C+2\operatorname{Tr}(AC)$ as in the annulus. These bounds use actual local ranks, not a global $O(V)$ source bound.

For channel $i$ with sink and probe plane counts $p_s,p_o$, put $p=\max(p_s,p_o)$. The spatial sink operator has disjoint site blocks; pairing its normalized spatial sum with the local probe and bounding the spin trace gives the source prefactor
$$
 \mathcal P_i=88\sqrt{p_sp_o}\,N^{q_i+3/2}P_m(\xi),\qquad
 q_i=4\ \text{for }c_i,\quad q_i=5\ \text{for }\tau_i,s_i.
$$
This pays both whole shifted sinks with absolute coefficients $1/2$. In particular for actual electric $\tau_1$, $\mathcal P_i=264N^{13/2}P_m(\xi)$ and $p=3$. The argument does not request a nonzero signed signal in any projection.

## Three unlogged prices at the original leading power

After $Z=(g/r)v$ and $Y=gy$, the volume factor is $g^{d+6}dr/r$. Compare at fixed $\vartheta$ relative to $\mathcal P_i\,J(\vartheta)\,Z_G(\vartheta)\,g^{d+6}$, the same scale used in the original leading formula before its radial log.

1. **Core $0<r<\sqrt g$.** With $s=r/\sqrt g$, the exact domain is contained in $\|v\|\le\sqrt3s^2$. The probability of that ball under the normalized $\lambda E_0$ Gaussian is bounded by $\min(1,Ks^{12})$, $K=36(\lambda V)^3$. Indeed the six-ball volume is $(27\pi^3/6)s^{12}$, while the normalizing $v$ Gaussian mass is at least $(2\pi)^3/[64(\lambda V)^3]$, using all six eigenvalues of $P$ at most four. The conditional truncated moment of $x=\|v\|^2$ is at most its full mean times the same probability, since $x$ and $\mathbf1_{x\le 3s^4}$ are oppositely monotone. Thus the source cost is $4A_p(1+\log K)/12$, using the exact radial integral and Gaussian mass ratio. Since $K<(27/10)^{49}<e^{49}$, this is less than $4A_p(25/6)$. In particular no $V^3$ volume loss is forced by the core.
2. **Outer central annulus $r_*<r\le R_c$.** Extend Gaussian integration over all $v,y$ only after applying the actual-domain source estimate (1). The radial integral is $\log 4<3/2$, so the cost is less than $6A_p$.
3. **Excluded transverse strip of the inner annulus.** In $\sqrt g\le r\le r_*$, the named action swap used $\|Y\|_\infty\le r_*$. On the omitted part $\|Y\|_\infty>r_*$, use the exact bound $\mathbf1\le (g/r_*)^2\|y\|^2$. The weighted moment is thus $B_p$ times that prefactor. For $0<g\le r_*^2$, $(g/r_*)^2\log(r_*/\sqrt g)\le r_*^2/(4e)<r_*^2/8$. The price is less than $4B_p r_*^2/8$.

Exact rational replay gives:

| Absolute numerator envelope | Central core | Outer central annulus | Excluded transverse strip |
|---|---:|---:|---:|
| Electric $\tau_1$ (also electric $\tau_2$), $p=3$ | $<76$ | $<28$ | $<2.1\times10^{-16}$ |
| All six original channel types with any of the three probes, $p\le6$ | $<151$ | $<55$ | $<4.2\times10^{-16}$ |

These are **unlogged** additive prices at $g^{d+6}=g^{9V-3}$; they are not percentages of a signed numerator and should not be subtracted from a finite normalized signal without the common denominator and matching constants. The very small named $g$ domain follows from the chosen chart radius, not a running-coupling result.

**Matching still required.** These estimates cover the actual-source regions **inside the stated central charts** outside the named action-swap annulus. They do not bound Gaussian-domain extension where no actual longest-row chart point exists, other normal/geometric cuts, the separate action-free source replacement, or the original signed vacuum margin. The true compact complement outside these charts has the [separate PR81 fixed-period $O_N(g^{9V-3})$ unnormalized bound](ward_six_channel_curvature_power.md); that implication alone does not give a numerical all-domain complement constant. The exact same-$\vartheta$ angular/Haar prefactors and coverage must be inserted once, in the same convention as the leading PR81 channel rather than with an independently normalized Gaussian.
