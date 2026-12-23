# Absolute spectral variation of the chiral overlap contacts at zero mass

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14, C18, D01, D04 and D10.
Li Botao, operator. OpenAI Codex GPT-6 /root, 23 December 2026 UTC.
Use [the two kinds of rows](overlap_clover_target_dec23.md)
and [bands (1)–(3)](overlap_clover_bands_dec23.md)
through **d70ae085f5e30f324983dea083a3ece87435e85a**.
Use $m=0$ at every cutoff. Keep the *unmodified*
ordinary rows, all their spectral labels and the corrected
equation block. Every ordinary row has one common chirality.
The equations need no chirality restriction.

## 1. Factorization on all strata

For each distinct massless singular value $s$ let $P_s$ be
its orthogonal projection and let $V$ stack the ordinary
rows $v_i^T$. Use $q=\dim_{\mathbb C}\ker D$ and
$p_{\rm red}$ as in [chiral residue (2)–(4)](surplus_chiral_equation_hierarchy.md),
blob **4affc3aef3242399142cbc634ebb320ba39982ab**.
Use the single value $s$ as a mark on every quadratic term
$$
     L_s=\frac a2\,\eta^T V P_s C^{-1}V^T\eta .
$$
With $M$ the actual equation matrix in bands (1), the
undivided marked polynomial is
$$
 \boxed{\displaystyle
  Z=Z_{\rm sat}
      \exp\left(\sum_{\substack{s>0\\{\rm distinct\ singular\ values}}}
                                                     L_s\right),
 \qquad Z_{\rm sat}=e^{\xi^T M\eta}p_{\rm red}
                         \frac{L_0^{q/2}}{(q/2)!}.}                 \tag{1}
$$
If $q=0$ use the zeroth power one. A zero $L_0$ is
understood when $P_0=0$. On positive subspaces $P_s$
commutes with chirality, and $D^+-1$ reverses chirality
there. Hence the compressed ordinary block at that very
mark is $a V P_s C^{-1}V^T$. The kernel-only positive lift
of chiral residue §2 gives $\epsilon^{q/2}p_{\rm red}$
and the exponent $\epsilon^{-1} L_0$ in this block.
Take the constant term at $\epsilon=0$. Higher powers
of $L_0$ vanish by its rank. This proves (1) **before**
identifying different singular values. In particular
the residue is a top power in the tags, with no choice
of individual kernel pairs left to sum.

Use the sum of exterior coefficient variations of bands §1
with total radius at most $R$. With $B_v$ the maximum
original row norm, orthogonality gives
$$
 \sum_{\substack{s>0\\{\rm distinct\ singular\ values}}}
 |v_i^T P_s C^{-1}v_j|
 \le\left(\sum_{s>0\ {\rm spectral\ blocks}}\|P_s\overline v_i\|^2\right)^{1/2}
     \left(\sum_{s>0\ {\rm spectral\ blocks}}\|P_s C^{-1}v_j\|^2\right)^{1/2}
 \le B_v^2 .
$$
Consequently
$$
  \boxed{\displaystyle
  \|Z-Z_{\rm sat}\|_{r,\mathrm{var}}\le
    \left(e^{aR^2 B_v^2/2}-1\right)
                              \|Z_{\rm sat}\|_{r,\mathrm{var}} .}    \tag{2}
$$
For exactly $h$ positive marks the multiplier is bounded
by $(aR^2 B_v^2/2)^h/h!$. The number of zero marks
is fixed at $q/2$ on this field. Distinct $h$ have
disjoint lists. A projected ordinary row of opposite
chirality in the kernel space cannot contribute to $L_0$.
If the kernel has even one missing direction in the span
of the projected ordinary tests, the saturated polynomial
vanishes for $q>0$.

This result is relative to the whole zero-mode term,
uniformly on every field since $B_v^2\le C\beta$.
It needs no condition on $aN$ beyond containing the
compact lift. In particular integration in the original
units of bands §3, including an absolute gauge multiplier,
gives (2) with $e^{C_R a\beta}-1$ and the respective
integrals. It gives no absolute estimate of the saturated
charge-four integral.

## 2. Absolute conclusion and its exact domain

On the index-zero sector an accidental kernel has both
chiralities. Its saturated term vanishes. For the
untwisted index $\nu$ the uncharged restriction therefore
satisfies
$$
 \mathbf1_{\nu=0}Z=
 p_0 e^{\xi^T M\eta}
       \exp\left(\sum_{\substack{s>0\\{\rm spectral\ blocks}}}L_s\right).
$$
This identity holds with **no selector** for a list whose
ordinary projections have rank less than four on every
nonzero-index kernel, by $|\nu|\in4\mathbb Z$. It also
holds without a selector on coefficients of excess less
than four. For each of these stated domains, with $Z'$
the selected polynomial or the indicated unrestricted
part and with the same coefficient restriction on the
comparison,
$$
 \boxed{\begin{aligned}
 \mathcal N(Z'-p_0 e^{\xi^T M\eta})&\le C_R a,\\
 \mathcal N(Z'-p_0 e^{\xi^T M^*\eta})&\le C_R\beta^{-1/60}.
 \end{aligned}}                                                     \tag{3}
$$
Here $\mathcal N$ is the integrated variation divided by
$Z_0$ of bands §3. For the first line use (2) with
$\|e^{\xi^T M\eta}\|_r\le e^{2R B_v}$.
Off the event $\mathcal B$ of [projection (1)](overlap_clover_projection_dec23.md)
one has $B_v\le C$. On it the multiplier costs at most
$C_R a\beta e^{C_R\sqrt\beta}$ including the mixed
factor. Its original probability is at most
$C a^{1/3}\beta^3$. Use bands (5) on balanced degrees
for the second line. Both estimates apply with an arbitrary
bounded gauge spectator of modulus at most one.
These are absolute estimates on all spectral partitions
simultaneously, including the sum of variations before
integration. No corresponding bound on the missing charge
sector follows from its zero *vacuum* probability.

After forgetting marks, on the support of $p_0$ the sum
of the positive $P_s$ is the identity. The ordinary exponent
in this unmarked computation is exactly
$a\eta^T V C^{-1}V^T\eta/2$. Thus at fixed spacing the
right hand side after vacuum normalization uses only finitely
many links for any fixed finite list and graph.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
