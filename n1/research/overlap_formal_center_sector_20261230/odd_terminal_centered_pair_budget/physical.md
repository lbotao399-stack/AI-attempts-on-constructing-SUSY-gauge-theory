# Normalization of original sources

The two uses of a pair must be kept distinct. The
microscopic trace probe is inserted **before** substitution.
Its integral is $z_1$ by preservation of the plus bra.
The terminal test in (1) acts **after** the unmarked
substitution. Its integral is $T_s$. Both use every tag
and the same fitted wave.

## 1. The ratio that suffices

Take $s=s_*$ and $D_{\rm mass}=e^{-u_0^A}z_1$.
Assume (16) for the fixed real fit. This uses the
terminal regular representation, local prices and
smooth reference estimates, not a marked comparison.
By (8),
$$
    D_{\rm mass}\ge
       L^{J-s} e^{-W_{s:J}} P_{s:J}^{-1} d_s .                    \tag{19}
$$
In particular the estimate is positive, even if one
only assumed nonnegative $c_1$ at the start. It is
an implication with substantial analytic premises.
For the following use also the independent Seed
hypotheses through its (14)–(18), excluding any lower
hypothesis. In Seed notation $B_*$ is the terminal
bound on the active product, and $u_*$ its trace probe
cost, distinct from the unmarked scalar $u_0^A$.
Define
$$
    \mathcal R_J=
       B_* L^{-(J-s)} e^{W_{s:J}}P_{s:J}/d_s .
$$
Then $B_*/D_{\rm mass}\le\mathcal R_J$ and
$D_{\rm mass}\le u_* B_*$ by Seed/restore (14).
In particular, for the fraction of (1),
$$
 \frac{L^{J-s}e^{-W_{s:J}}d_s}{u_* B_*}
      \le F_s\le P_{s:J}.                                        \tag{20}
$$
The lower comparison needs the marked upper estimate
on the **microscopic** probe. For all rates below require
the uniform scalar bound in
terminal §3, or a uniform bound on $E_s$ at the fixed
side. Thus under (17) use $d_s$ independent of $J$.
Use $|\zeta_j|\le C_{L,h}w_j$, so that
$\sum_{j=s}^{J-1}|\zeta_j|\le C_\epsilon(1+J)^\epsilon$
for every fixed $\epsilon>0$ by $S_y=y^{o(1)}$.
Using Seed (15) in place of $u_* B_*$ for the same
upper comparison, (20) yields
$$
    e^{-C_{d,\epsilon}(1+J)^{1/2+\epsilon}}
      \le F_s\le C_{L,x,\alpha}(1+J)^{-\gamma}
                      \qquad(0<\epsilon<1/2) .                   \tag{21}
$$
The lower constant in the exponent includes the fixed
fit and all stop costs. Thus under both sets of inputs
the fraction cannot be bounded above by a positive
power of $a$ or below by a fixed positive constant.
No two-sided polynomial rate is obtained. In particular
the inverse product gain in (19) must be kept **alongside**
the wave, which need not be bounded above by a logarithm.

## 2. Signed two-source bound and restoration

Use exactly Seed/physical (10)–(12) and F/sources.
In the basis $T_i=-i\sigma_i/2$ use real Lie coordinates.
Take columns of the six corrected clovers $Y=F_{\rm clover}/g_{\rm bare}$,
$g_{\rm bare}=2/\sqrt{\beta_{\rm bare}}$, or
$(YY^T)^{-1/2}Y$ with zero value at rank loss. Use
$a^2$ times each column and the prescribed spin profile
at each site. Carry the signs of the lifted paths also
on the profiles. With $V_o$ stacking these ordinary rows,
the massless two-ordinary source block in units of $z_1$
is exactly
$$
 \frac a{z_1}\int c_1 V_o\Pi_{\ker D}C^{-1}V_o^T\,d\mu_B .           \tag{22}
$$
It has the opposite sign in field order. Use the usual
$1/2$ for the skew form in odd variables. This is
F/sources (18) with the source-to-field sign. At this
degree the ordinary and mixed contacts multiplying
the empty pairing vanish. They must still be kept in
higher coefficients. Use left equation sources $\xi$
before ordinary $\eta_o$, equation stack $F_eD_m$
with the $a^{-1/2}$ factor in $F_e$, ordinary stack
$\sqrt a\,V_o$ and self-subtraction
$\exp(-\xi^TF_eD_m C^{-1}F_e^T\xi/2)$.
The surviving mixed and ordinary exponents are
$G=\xi^T F_e C^{-1}\sqrt a\,V_o^T\eta_o$
and $H_f=a\eta_o^T V_o C^{-1} V_o^T\eta_o/2$.
Use the actual microscopic mass coefficient, including
the Euler correction of Seed (11). Extra zero lines
annihilate (22) but may contribute to higher words.
Keep the latter undivided until **after** integration.

Write $A_2$ for the compensated quadratic coefficient,
$P_0$ for the complete no-probe active product in Seed,
$S_G$ for its extracted single mixed scalar in the
exponent, and $\overline G=\int c_1G\,d\mu_B/z_1$.
At the fixed site radii and with all placement counters
of Seed, its (18)–(20) give
$$
 \begin{aligned}
 \|A_2/D_{\rm mass}\| &\le b_*^2\mathcal R_J ,\\
 \|(P_0-A_2)/D_{\rm mass}\|
      &\le (b_*^4+b_*^2(c_*+h_{\rm end}))\mathcal R_J ,\\
 \|S_G-\overline G\| &\le u_* c_*\mathcal R_J .                    \tag{23}
 \end{aligned}
$$
Here $b_*,c_*,h_{\rm end}$ are the physical de-inflation
costs of Seed (12),(16), unrelated to the cover radius.
For the first line take the coefficient with its two
centered-letter counters. No scalar alone survives there.
The third line uses the signed, single-probe identity
of Seed (19), retaining the correlation with the gauge
observable. All these bounds are on coefficients after
integration. There is no use of a factorized cofactor
law for a pair and its contacts.

At fixed side $\mathcal R_J\le a^{1-o(1)}$ because
$B_*=O_d(1)$ under the stated Seed assumptions. Thus
(23) gives upper bounds $a^{5-o(1)}$, $a^{8-o(1)}$ and
$a^{3-o(1)}$ respectively. With the separate local moment
input of F/sources (15) at a sufficiently large fixed side
and the doubled-radius bounds required by Seed, (19)
supplies exactly the lower hypothesis for its restoration
at this **given** target. For
$\mathcal I_l=z_1^{-1}[m^l]\int\mathcal Z_m\,d\mu_B$ this
gives the conditional estimates of Seed (22),
$$
 \|\mathcal I_0\|\le a^{5-o(1)},\quad
 \|\mathcal I_0-e^{\overline G}A_2/D_{\rm mass}\|
    \le a^{6-o(1)},\quad
 \|\mathcal I_1-e^{\overline G}\|\le a^{1-o(1)} .
$$
The subtractions, label alphabet, profile margins and
ordering are unchanged. An explicitly removed contact
is omitted on both sides. No new marked recurrence
or unconditional continuum estimate is asserted.

For arbitrary larger fixed sides (7)–(8) still hold
without any regular expansion. One can also substitute
the separate lower bound for $D_s$ from the argument
before Odd/normalization (18) into (19)–(20) under its
real-matching and holomorphic assumptions at almost every
common target. It does not settle an exceptional prescribed
target. The finite condition (17) gives no such extension
to unbounded $d$ at a fixed $x$.
