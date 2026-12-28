# Absolute height variation with one unrestricted positive pair

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. XuGap U1.U08, U1.U09 and adjoint overlap D01.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input **0e9f38562594c3a9f8cc610157f296efaf240a95**.

Keep the fitted massless SU(2) adjoint Majorana half-overlap, four
antiperiodic spin axes, periodic gauge links, fixed smooth collar and
orientation, zero angle, trivial imposed center, positive exponent,
all saturations and one original signed vacuum division. Use the
almost-every-coupling and zero-energy selections of the increasing
schedule. Take the cutoff limit at fixed selected period before the
period limit. Assume the hypotheses of the cited adjoint results,
including [November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
blob **693327be07b624cd7c98344da10f6c6bab533fbb**, §§7–16 and
118–120, in particular Proposition 118.6 and Lemma 118.7, pp. 954–955.

* [Compression (1)–(2)](critical_compression_dec28.md)
  **6edc10382176e85ec733d771383ed4fd739c6afe**.
* [Defect (1)–(3)](critical_defect_dec28.md)
  **2f4ac0f231810610220c408b37a45c2804b0dd13**.
* [Edges (1), (3)–(4)](../overlap_adjoint_20261205/overlap_window_edges_dec28.md)
  **075f21161c9518960b90aede9aac5b3ad52c527c**.
* [Log §1, whole remainder](../mass_gap_d01_ultrasoft_inverse_observer_scope_dec29/D01-original-multislot-log-upper-window-and-annealed-observer-Gram-dec28.md)
  **54e4b4d9a54e1720d0d458567a3cdbeea83b1460**.
* [Cartan §§1–3, repeated positive pairs](../mass_gap_d01_ultrasoft_inverse_observer_scope_dec29/D01-actual-all-AP-flat-Cartan-multislot-ultrasoft-saturation-obstruction-dec28.md)
  **d34c16ef7a10addb145d07923792d4e67bc3c9cf**.

## 1. Restricted factors

Use Compression and Defect, including the quantifiers and (1)–(3)
of Defect. Use either $L_c=A_c$ or $L_c=A_c+G_c$ consistently for
centered or bare readings. For $b>0$ define
$$
 v_b(c)=\min(1,c/b),\qquad
 V_b=\sum_{c>0}v_b(c)\|L_c(h,h)\|,\qquad
 V_b^t=\sum_{c>0}v_b(c)\|L_c(t,t)\|.
$$
Here $b$ is an absolute height in singular-value units. It plays
the role of $ab$ in Edges (3). The following conclusions apply
also with $v_b$ replaced by any smaller nonnegative weight, the
same on the two matrices.

For $q/b\le P_N$ we have
$$
 V_b\le P_N,\qquad V_b^t\le Cx^\eta q/b+qP_N,\qquad
 [\kappa\,|V_b-V_b^t|^2]\le\epsilon_N .                              \tag{1}
$$
Indeed the sum of the $G_c$ norms is at most $\|h\|^2$ and
likewise for $t$, hence rapid pointwise. For $A_c$ use
$v_b(c)k_c\le 1/b$ and orthogonality as in Defect §3. To get
the last bound replace first one and then the other $h$ by $t$.
Either discrepancy is $g+\tau H$. The $g$ piece against any
remaining $w=h,t$ costs at most $\|gK\|\|w\|$ after summing
absolute matrix norms. The $\tau H$ piece costs at most
$\|\tau\|\|H\|\|w\|/b$. Thus the sum of all weighted norm
differences is bounded by
$$
        P_N\big(\sqrt q\|gK\|+(q/b)\|\tau\|+q\big).
$$
Its square integrated with $\kappa$ is rapid by Defect (2)–(3).
This also proves the same rapid square bound on the sum of norms
of the weighted matrix differences, with no cancellation between
different heights.

Write $\widetilde U,\widetilde U_d$ for Defect §3 with $L_c$.
In the bare case the added norm in each is at most $qP_N$.
By (1), for any fixed finite number $l$ of such restricted factors,
$$
 \begin{aligned}
 \left[\kappa\prod_{i=1}^l V_{b_i}\right]
  &\le C\prod_i D_i+\epsilon_N,\\
 \left[\kappa\widetilde U\prod_{i=1}^l V_{b_i}\right]
  &\le C x^{\eta/2}\prod_i D_i+\epsilon_N,\\
 \left[\kappa\widetilde U_d\prod_{i=1}^l V_{b_i}\right]
  &\le C (d/q)\prod_i D_i+\epsilon_N,\qquad 0<d\le 1/2,
 \qquad D_i=x^\eta q/b_i .
 \end{aligned}                                                       \tag{2}
$$
To prove this replace each restricted factor by $V^t_{b_i}$.
Each error has the rapid square bound times a pointwise
polynomial from all other restricted factors. Use Cauchy in
$\kappa\,d\mu/\mathcal Z$, with the other square bounded by
$[\kappa]$ or $[\kappa\widetilde U^2]$. Defect (3) bounds these by
$C$ or $Cx^\eta$. For the main terms use the deterministic bounds
of (1) before integrating the possible free factor by Defect (3).
The proof includes $l=0$. It allows a free factor on the entire
positive half even on fields where the smallest positive height is
arbitrarily close to zero. It does not require any upper bound on
$\widetilde U$ pointwise in $N$.

## 2. From products to the original coefficients

At fixed $r,m$ let $Y_M$ be the coefficient of $z^M$ in (1) of
Compression on a fixed list of $2r+2m$ output rows, with chiral
splitting if needed. Restrict to draws of this nullity, and allow
arbitrary measurable output coefficient rows of bounded lengths at
the held reference. Let $|Y|(\psi)=\sum_M\psi(M)|Y_M|$ for
nonnegative histogram weights. We can also use the exterior Hilbert
norm of the coefficient in place of $|Y_M|$ before evaluating the
list.

Suppose for any listing $c_1,\ldots,c_m$ of $M$ the weight is
bounded by the sum over all permutations $\pi$ of
$\prod_i w_i(c_{\pi(i)})$. Then
$$
 |Y|(\psi)\le C\kappa\prod_{i=1}^m
                \sum_{c>0}w_i(c)\|L_c(h,h)\| .                       \tag{3}
$$
Indeed after compression expand the degree $2m$ exponential as
an ordered product sum divided by $m!$. For a given multiset this
sums all and only its orderings as ordered value tuples, including
the actual factorial for repetitions. Bound the wedge norm by the
product of Hilbert norms times a constant for this fixed degree
(e.g. by the finite shuffle formula). Pull back the output test by
the exterior Gram bound. Finally permute the ordered tuple indices
in the nonnegative sum, retaining repeated values. The argument
uses no independence of lines. In particular (2) applies directly
to (3) with all but at most one of the $w_i$ bounded by the
corresponding $v_{b_i}$, the last bounded by one or by the
indicator of $(0,d]$. With two unrestricted factors alone we have
$$
 [|Y|(1)]\le Cx^\eta\quad(m=2),\qquad
 [|Y|(1)]\le Cx^{\eta/2}\quad(m=1),\qquad
 [|Y|(1)]\le C\quad(m=0).                                           \tag{4}
$$
This follows from Defect (3) with the bare correction as above.
These are absolute estimates for grouped coefficients inside
the original preweight integral, unchanged by multiplication by
any bounded history observation. They permit projection onto a
singular stratum even when $p_0$ vanishes identically there.

For a regular field one can also take absolute values over
**ordered** projected slot assignments at fixed $M$ in these
same upper estimates. There are no compulsory slots, $h=B$,
and the uncompressed expansion of each projected word is a sum
over pairings matching equal heights. Each pairing is bounded
by the same ordered product times the test row costs, and the
number of assignments per histogram is at most $(2m)!$. For
a singular field it matters that the compulsory form was wedged
before taking absolute values. An individually filtered endpoint
of a positive pair may still use the $H$ rows of Compression,
so (3) is asserted there only for the histogram grouping.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
