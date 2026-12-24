# Strong relative energy deformation with the original terminal normalization

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Overlap-adjoint-20261205, C14.2 and C18. Li Botao, operator. OpenAI Codex GPT-6 /root,
24 December 2026 Pacific time. Input main **0f9834ae9be77de7cd29a3cc454da17e435f664d**.
Use [the massless terminal gap](overlap_terminal_gap_equivalence_dec23.md) and
[the paired residual estimate](overlap_terminal_energy_residual_dec24.md).
The missing estimate is a fixed positive-probability gap in the unrestricted top law.

## 1. Terminal response under a relative energy deformation

Keep the massless overlap $D$, all transported rows $Q$, $t=2/(b-1)$,
$L=D+tQ^\dagger Q$ and the complete physical gauge law.
For $0\le B\le D^\dagger D$ in Hermitian form order, put $L_\eta=L+\eta B$, $\eta\ge0$.
Let $\mathcal A_t=(1+t)(1-t QL^{-1}Q^\dagger)$ denote the actual terminal
quadratic on positive top support. Define $\mathcal A_{t,\eta}$ by the
same read with $L_\eta^{-1}$. The trial equation alone changes.
Choose $B=D^\dagger D$ for a chirality- and charge-compatible trial.
The norm bounds do not need those symmetries of $B$.

For the proof set $D_e=D+e\,1$ with $e>0$. Normality and the overlap
circle relation $\operatorname{Re}D=D^\dagger D$ give
$D_e^\dagger D_e,D_eD_e^\dagger\ge B$.
Thus $\|B^{1/2}D_e^{-1}\|,\|D_e^{-1}B^{1/2}\|\le1$.
An invertible accretive matrix has accretive inverse by sandwiching
its Hermitian part between the two inverse factors.
The inverse of an identity plus an accretive matrix is a contraction.
Apply the inverse identity to $\eta B$:
$$
 B^{1/2}(D_e+\eta B)^{-1}
 =(1+\eta B^{1/2}D_e^{-1}B^{1/2})^{-1}B^{1/2}D_e^{-1}.
$$
Its norm is at most one and the adjoint argument gives the other order.
Apply the same identity to $tQ^\dagger Q$, using accretivity of
$Q(D_e+\eta B)^{-1}Q^\dagger$ and $\|Q\|=1$. This gives
$$
 \|B^{1/2}(L_\eta+e\,1)^{-1}Q^\dagger\|,
 \ \|Q(L_\eta+e\,1)^{-1}B^{1/2}\|\le1.                            \tag{1}
$$
On positive top support $L$ has positive definite Hermitian part,
as in paired residual (1), and $L_\eta$ does too.
Pass to $e\downarrow0$ in (1) even at a kernel of $D$.
The inverse identity and the two bounds (1) at $\eta$ and zero give
$$
 \boxed{\ \|\mathcal A_{t,\eta}-\mathcal A_t\|\le (1+t)t\eta.\ }      \tag{2}
$$
Since $\operatorname{Re}L_\eta\ge(1+\eta)B$, the energy inequality also gives
$\|B^{1/2}L_\eta^{-1}B^{1/2}\|\le1/(1+\eta)$.
In the finite resolvent expansion
$$
 L^{-1}=\sum_{j=0}^{k-1}(\eta L_\eta^{-1}B)^jL_\eta^{-1}
                +(\eta L_\eta^{-1}B)^kL^{-1},\qquad k\ge1,
$$
bound the two end factors of the remainder by (1) and the $k-1$ inner
factors by the energy inequality. The terminal error is at most
$(1+t)t\eta^k/(1+\eta)^{k-1}$. The $k=2$ read is the corrected trial
of the paired residual proof. The factor $t$ survives at detected zero modes.

In fact $\ker\mathcal A_{t,\eta}=Q(\ker D)$ on positive top support.
If $\mathcal A_{t,\eta}u=0$, set $v=tL_\eta^{-1}Q^\dagger u$.
Then $Qv=u$ and $(D+\eta B)v=0$, so $v\in\ker D$ by its Hermitian part.
Conversely for $v\in\ker D$, $L_\eta v=tQ^\dagger Qv$ since $Bv=0$.
Every truncated read above also annihilates $Qv$ by the same identity
and the vanishing of all terms containing $Bv$.

## 2. Compensated determinant in original vacuum units

Write $r=\operatorname{rank}Q$ and $p_c=(1+t)^{-r/2}|\det L|^{1/2}$.
Since $B$ annihilates $\ker D$, define
$$
 W_\eta=\big|\det(1+\eta B^{1/2}D^+ B^{1/2})\big|^{1/2}.
$$
Here $D^+$ is the inverse on nonzero eigenspaces and zero on $\ker D$.
The sandwiched inverse is accretive, so $W_\eta\ge1$.
Since $D+\eta B=(1+\eta BD^+)D$, interchange the two factors inside
the determinant to obtain $|\det(D+\eta B)|^{1/2}/W_\eta=|\det D|^{1/2}$,
also at zero.

For $e>0$ put $K_e=QD_e^{-1}Q^\dagger$ and
$K_{\eta,e}=Q(D_e+\eta B)^{-1}Q^\dagger$. Both are accretive.
The bare bounds used for (1) and the inverse identity give
$\|K_{\eta,e}-K_e\|\le\eta$. Consequently
$(1+tK_{\eta,e})(1+tK_e)^{-1}$ and its inverse each have norm
at most $1+t\eta$. The determinant factorization gives
$$
 \frac{|\det(D_e+tQ^\dagger Q+\eta B)|^{1/2}}
      {|\det(1+\eta B^{1/2}D_e^{-1}B^{1/2})|^{1/2}}
 =|\det D_e|^{1/2}|\det(1+tK_{\eta,e})|^{1/2}.
$$
The identity at $\eta=0$ uses $K_e$ on the right.
Pass to the limit in both undivided inequalities using
$B^{1/2}\ker D=0$. Then at each admitted field
$$
 \boxed{\quad
 (1+t\eta)^{-r/2}p_c
   \le \frac{(1+t)^{-r/2}|\det L_\eta|^{1/2}}{W_\eta}
   \le(1+t\eta)^{r/2}p_c .\quad}                                  \tag{3}
$$
Both $L$ and $L_\eta$ have kernel $\ker D\cap\ker Q$, by their
Hermitian parts. Formula (3) retains positive top weights on
vacuum-null fields. For nonnegative terminal strengths $T$ in
$Q^\dagger TQ$, the same proof uses $1+T^{1/2}K T^{1/2}$ on
the range of $T$. The resulting cap is $(1+\|T\|\eta)^{\operatorname{rank}T/2}$.
The original contact factor appears on both sides.

## 3. Multiplicative gap comparison at reciprocal source strength

At $e>0$ the terminal matrices are $(1+t)(1+tK_e)^{-1}$ and
$(1+t)(1+tK_{\eta,e})^{-1}$ by the inverse formula.
The product of the second times the inverse of the first differs from
the identity by $(1+tK_{\eta,e})^{-1}t(K_e-K_{\eta,e})$, of norm at most $t\eta$.
Interchanging the two matrices gives the same bound for its inverse.
Apply both estimates to each terminal vector and let $e\downarrow0$.
On positive top support,
$$
 \boxed{\ (1+t\eta)^{-2}\mathcal A_t^\dagger\mathcal A_t
 \le\mathcal A_{t,\eta}^\dagger\mathcal A_{t,\eta}
 \le(1+t\eta)^2\mathcal A_t^\dagger\mathcal A_t .\ }                \tag{4}
$$
At $\eta=1/t$ the singular-value comparison costs at most a factor two
even at vanishing singular values. At $\eta=t^{-1/2}$ the log weight
error and the additive gap error are bounded by constants times $\sqrt t$
at fixed rank. For $B=D^\dagger D$ put $m=1/(1+\eta)$ and $D_m=m+(1-m)D$.
Then $D+\eta B=(1+\eta)DD_m^\dagger$ and
$$
 W_\eta=|\det(1+\eta D^\dagger)|^{1/2}
       =(1+\eta)^{n/2}|\det D_m|^{1/2},
$$
where $n$ is the fine complex dimension. The compensator is divided
out fieldwise. A fine singular value $x$ becomes
$x\sqrt{1+\eta(2+\eta)x^2}$ in $D+\eta B$. At $x=ct$ and $\eta=1/t$
the ratio is $\sqrt{1+(1+2t)c^2}$, finite at fixed $c$.
An exact zero is unchanged. The deformation leaves the low-band
problem present at thermal resonance and at accidental or charged nulls.

Denote the middle weight of (3) by $\widetilde p_c$. On positive top support,
$$
 \widetilde p_c\,|\det\mathcal A_{t,\eta}|^{1/2}
   =|\det(D+\eta B)|^{1/2}/W_\eta
   =|\det D|^{1/2}.                                               \tag{5}
$$
The first identity follows by moving the terminal row factors
to the fine side in the determinant of $1-tQL_\eta^{-1}Q^\dagger$.
At zero top weight both sides vanish when the product is defined as zero.
Thus the compensated normalized law $\widetilde{\mathbb P}_t$ has mean
$|\det\mathcal A_{t,\eta}|^{1/2}$ equal to the original $Z_0$
divided by the compensated integral. This trial determinant identity
does not require quartet multiplicities.

Let $\Lambda_t=(1+t\eta)^{r/2}$. The two normalized laws have density
ratios between $\Lambda_t^{-2}$ and $\Lambda_t^2$.
A trial gap $\delta$ of probability $p$ under the compensated law
gives a physical gap at threshold $\delta/(1+t\eta)$ of probability
at least $p/\Lambda_t^2$. Equations (3) and (5) also give
$Z_c/Z_0\le\Lambda_t/(p\delta^{r/2})$, where $Z_c=\int p_c\,d\mu_\beta$.
These implications use original massless vacuum units.

## 4. One-power transfer and remaining gate

Use the same $\eta$ at $t$ and $2t$ in the
[forward likelihood](overlap_two_list_forward_gate_dec22.md).
The compensated determinant ratio is between
$(\Lambda_t\Lambda_{2t})^{-1} R_2$ and $\Lambda_t\Lambda_{2t}R_2$
by (3). Here $R_2$ is the ratio of the complete physical polynomial
before its contact division at those two strengths.
Use the same contacts for the trial ratio. Since $R_2\le2^{r/2}$,
the likelihood error is bounded by $2^{r/2}(\Lambda_t\Lambda_{2t}-1)$.
The same density-ratio bound transfers a strict two-list margin at
$\eta=t^{-1/2}$ and fixed $r$, if such a margin is shown for the trial.
This does not assign physical mark-list factorization to the trial.

For a shared coarse predictor, compare the physical gap with the trial
gap clipped to $[0,1]$. Their $L^2(\mathbb P_t)$ distance is at most
$(1+t)t\eta$ by (2). The predictor error of the clipped trial in this
norm is at most $\Lambda_t$ times its norm in
$L^2(\widetilde{\mathbb P}_t)$. In the latter use the exact nested
conditional norm decomposition, including the variance of discarded
means and remaining predictor bias. This comparison uses one density
power. At the physical terminal size the comparison errors at
$\eta=t^{-1/2}$ are eventually smaller than $\beta^{-3/50}$.
The [two-loop safe arc](overlap_two_loop_normalization_handoff_dec23.md)
still requires a source-preserving estimate of the trial displacement
and the physical holonomy weight. The deformation compensates the
fine vacuum determinant exactly and gives no bound on one low quartet
from clipped pressure. No uniform normalization, coupled trajectory,
gate or score change follows without a trial-law estimate.

Replay from the repository root:

    python3 -I -B -W error n1/research/overlap_adjoint_20261205/check_overlap_terminal_relative_energy_dec24.py
