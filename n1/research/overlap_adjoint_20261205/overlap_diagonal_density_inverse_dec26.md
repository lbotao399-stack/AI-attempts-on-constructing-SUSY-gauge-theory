# Inverting the one-field reading for a general localized input

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D08, D09, D12, F01, F05 and F06.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **29a709ab6e9cd10685fbbfb433c75c18d7d22df0**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Assume the November inputs including the profile and support
estimates of Proposition 118.6 and Lemma 118.7 on pp. 954–955,
and the cited adjoint estimates. The donor's (126.22) on
pp. 1038–1040 uses separation. Only the adjoint Products
prescription will be used at coincident arguments.

* [Generation §§1–6, (2)–(20)](overlap_schedule_generation_dec26.md)
  **702d2bc52d65bc6a58f90f4540b00a5fa5a1c3b1**.
* [Short §§1–3, (1)–(4), (8), Lemma 1](overlap_schedule_short_distance_dec26.md)
  **405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2**.
* [Columns §§1–4, (1)–(8)](overlap_schedule_columns_dec26.md)
  **0af3494e8e99bbc22130965f8848da43fbe0af50**.
* [Products §§1–5, (1)–(10)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Alignment §§1–2](overlap_schedule_common_dec26.md)
  **c07cdcd69795530093b3566ba10ce8640ca61923**.
* [Step §§1–2, (1)–(5)](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.

## 1. The one-field estimate

Use the common massless adjoint Majorana overlap schedule,
periodic SU(2) links, spin antiperiodic on all four axes,
trivial center background, all saturated terms and the one
original vacuum denominator. Use Generation §2 on this
schedule. At a large interior level $q$ of spacing $a_q$
write $M=M_{0,q}=a_0/a_q$. With $x_q$ the running parameter
and $\lambda=1+\log\log x_q$, Generation (2) uses
$P_q=e^{\lambda^3}$ and a lower level $q'$ with
$$
             e^{\lambda^{7/2}}\le R=M_{q',q}\le e^{2\lambda^{7/2}}.
$$
In particular for any fixed $C,\delta>0$,
$P_q^CR^C\le C_\delta M^\delta$ since $\log M\ge c x_q$.

Fix a dimension $\varpi\ge5$ of either parity and put
$\theta=\varpi+3/4$. The space $V_{\le\varpi}$ of Generation
§2 contains the local polynomial readings of that parity
through this dimension. Fix a smooth compact profile $\psi$
of integral one in the rescaled coordinates. At a root
$o\in\Lambda_q$ take the single field $O(d,\psi)_o$ of
Generation (3), with $d\in V_{\le\varpi}$. In the one-root
placement of Generation §3 call its evaluated nonscalar arrays
$G^\psi_s(d)$ and the map of Generation (7) on them $\ell(d)$.

**Proposition.** For all sufficiently large interior $q$ the map
$d\mapsto\ell(d)$ is invertible, with
$$
       \|\ell^{-1}\|\le C P_q^C R^{\varpi}.
                                                                    \tag{1}
$$
The bound is uniform in period and cutoff above the window
of Generation, and holds for any fixed finite choice of the
profiles, including ones supported away from the root.

*Proof.* Use $w=\varpi$ in Generation (9) for this **one**
label. The lift $D_q$ of Generation (6) has readings
$P D_q=1$. Put $z=\ell(d)$, let $F_q=D_qz$ and propagate
$F_s=T_sF_{s+1}$ with no forcing. At each level in the
window $F_s$ is in the range of $D_s$, by the defining
recursion for those lifts. Thus every $Q_s$ and $z_s$ of
Generation (6) for this input vanishes down to the fixed
reference $r_*$, and (7) gives $\ell_\varpi(F)=z$. By
the one-root bound of Generation (4) at the lowest
dimension $w_0=3$ or $7/2$,
$$
 \begin{aligned}
 |F_{q'}|&\le P_q^C R^{-w_0+1/100}|z|,\\
 |G^\psi_q(d)|+|F_q|&\le P_q^C(|d|+|z|).
 \end{aligned}
$$
Indeed each linear step costs at most $C_jL^{-w_0}$
with $C_j\le L^{1/600}$ and the initial compact lift
costs at most $P_q^C$. For the second line use Short
Lemma 1(a), including the sum over roots at $q$,
and Generation (3). Apply Generation (5) to
$G^\psi-F$, whose forcing and $\ell_\varpi$ both vanish.
This gives
$$
 |G^\psi_{q'}(d)|
       \le P_q^C\big(R^{-\theta}|d|+|z|\big).
                                                                    \tag{2}
$$

For the maps $\mathcal R,S$ of Generation (9), apply
$S^{-1}\mathcal R$ before multiplying the output of
dimension $w'$ by $R^{w'}$. The error in $\tau$ is
estimated **after** this multiplication. By linearity
scale the one-label estimate from unit vectors. With
$\mu_\psi$ the Taylor moment map of Generation (8),
$$
 \begin{aligned}
 |\mu_\psi(d)|\le P_q^C\big[
 R^\varpi|z|+
 (R^{\varpi-\theta}+R^{-3}+R^{-\varpi})|d|\big].
 \end{aligned}
$$
Each nonconstant moment in (8) raises dimension by at
least one. The constant moment is one, so the inverse of
$\mu_\psi$ is a fixed finite geometric sum. The coefficient
of $|d|$ after applying its norm tends to zero by the
window inequalities. Absorb it and use equal dimensions
of domain and range. This proves (1). $\square$

## 2. Consequence for an inhomogeneous input

Use the same root and parity. Suppose an evaluated one-root
sequence has the linear part $T_s$ and forcing $B_s$ of
Generation (4), so $G_s=T_sG_{s+1}+B_s$ below $q$. Assume
$$
            |G_q|\le b,\qquad |B_s|\le b M_{s,q}^{-\theta}
                          \quad (0\le s<q).
$$
No comparison with a free product is required of this
sequence. There is a unique $d$ for which the sequence
$G-G^\psi(d)$ has zero reading (7) of Generation. For
each $\delta>0$,
$$
 |d|\le C_\delta M^\delta b,\qquad
 |G_s-G^\psi_s(d)|\le C_\delta M^\delta b\,M_{s,q}^{-\theta}
                          \quad (0\le s\le q).
                                                                    \tag{3}
$$
Indeed Generation (7) gives $|\ell_\varpi(G)|\le P_q^C b$.
Apply (1) to this vector. The new initial cost is at most
$b+P_q^C|d|$ and the forcing is unchanged. Generation (5)
therefore proves (3), spending the loss $\delta$ on the
whole fixed product of $P_q$ and $R$ powers.

The application to a coefficient on a set of labels requires
that the correcting field first enters on that whole set,
with no product involving another label in it. Otherwise the
forcing would change. In particular (3) makes no assertion
about free contractions of a coincident list or about
numerical terms in the exponent.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
