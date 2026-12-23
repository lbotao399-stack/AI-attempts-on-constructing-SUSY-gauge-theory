# Exact terminal-gap equivalence for unrestricted normalization

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, adjoint overlap C14 and C18. Human operator
Li Botao. OpenAI Codex GPT-6 `/root`, 23 December 2026 UTC. Input main
**f3ef63682e49e49971850ab0b7c8b5f231a37a85**.

## 1. The actual terminal response quadratic

Keep the complete physical source and unrestricted gauge law of merged
#735--#746.  Let $Q$ be the full terminal coisometry, $P=Q^*Q$,
$L_t=D+tP$, and use the original equal source strength $t>0$.  On the
positive terminal-top support define the actual response matrix

$$
 \mathcal A_t=(1+t)\left[1-tQL_t^{-1}Q^*\right].                \tag{1}
$$

This is the terminal quadratic of
`overlap_terminal_prediction_dec16.md`, with
$t=(bc_b)^{-1}=2/(b-1)$.  It preserves all terminal rows, images and
contacts.  On $p_0=\operatorname{Pf}(CD)>0$, put

$$
 K=QD^{-1}Q^*=1+H_T,
 \qquad \rho={t\over1+t}.
$$

The Woodbury identity gives

$$
 QL_t^{-1}Q^*=K(1+tK)^{-1},
 \qquad
 \boxed{\mathcal A_t=(1+\rho H_T)^{-1}.}                        \tag{2}
$$

The chiral identities used in #735 make $H_T$ anti-Hermitian and
off-diagonal.  Writing its positive-to-negative block as $A$, one obtains

$$
 \mathcal A_t^*\mathcal A_t=(1-\rho^2H_T^2)^{-1},
 \qquad
 (\mathcal A_t^*\mathcal A_t)|_{P_+}
       =(1+\rho^2A^*A)^{-1}.                                   \tag{3}
$$

Thus the positive Kramers-doublet representatives of the squared singular
values below one are

$$
 g_j(t,U)={1\over1+\rho^2\lambda_j(U)},                         \tag{4}
$$

where the $\lambda_j$ are the positive doublet representatives of #746.
Pad with unit values to the fixed positive number
$M=\min(n_+,n_-)\ge1$.  Let

$$
 g_*(t,U)=\sigma_{\min}(\mathcal A_t)^2
$$

on the non-null stratum.  On a vacuum-null field of positive terminal-top
weight, define $g_1,\ldots,g_M$ directly as the Kramers representatives of
the squared singular values of the actual contraction (1), padding by units.
The determinant identity below forces at least one of them to vanish, so
$g_*=0$ there.  Fields of zero terminal-top weight do not enter its law.
This defines both the individual factors and the actual least squared
singular value without using $D^{-1}$ on a null field.

## 2. Contact probability and the product identity

Let $F_U(t)$, $\mathcal Z(t)$, $Q(t)=Z_0(1+t)^n$, $X(t)$ and
$x(t)=X(t)/Q(t)$ be exactly those of #743 and #746.  The determinant identity
of the actual response is first proved on $p_0>0$.  It extends algebraically
to every field with $F_U(t)>0$, because there $L_t$ is invertible and both
sides are the same complementary minor of the finite matrix in (1).  Thus

$$
 {p_0(U)(1+t)^n\over F_U(t)}
   =\prod_{j=1}^{M}g_j(t,U),                                    \tag{5}
$$

where the left side and the product are zero on the null top support.
Integrating (5) in the complete terminal-top law gives

$$
 \boxed{\mathbb E_t\prod_{j=1}^{M}g_j
 = {Q(t)\over\mathcal Z(t)}={1\over1+x(t)}.}                    \tag{6}
$$

Equivalently, the exact chiral-pair-or-null event of #746 has probability
$x/(1+x)$, and its complement is the determinant in (6).  This is the
original massless vacuum contact contribution, not a comparison law.

Since every $g_j\in[g_*,1]$,

$$
 \boxed{\mathbb E_t g_*^M
 \le {1\over1+x(t)}\le\mathbb E_t g_*.}                          \tag{7}
$$

Thermal resonance, accidental kernels and charged-sector saturation all
remain in $g_*$ and the same top law.  No exceptional field or low quartet
has been removed.

## 3. Exact equivalence with a fixed positive-probability gap

At fixed terminal resolution, $M$ is fixed.  The following two statements
are equivalent uniformly along the fine-cutoff sequence:

1. $\mathcal Z(t)/Q(t)$ is uniformly bounded.
2. There are fixed $p>0$ and $\delta>0$ such that
   $\mathbb P_t\{g_*\ge\delta\}\ge p$.

Indeed, statement 2 and (6) give the explicit bound

$$
 \boxed{{\mathcal Z(t)\over Q(t)}\le {1\over p\delta^M}.}       \tag{8}
$$

Conversely, if $\mathcal Z/Q\le C$, equation (7) gives
$\mathbb E_tg_*\ge1/C$.  For a random variable in $[0,1]$,

$$
 \boxed{\mathbb P_t\left\{g_*\ge{1\over2C}\right\}
       \ge {1\over2C-1}.}                                      \tag{9}
$$

This rederives the existing fixed-resolution gap formulation of
`overlap_terminal_prediction_dec16.md` and the normalization handoff
directly from #743/#746, and supplies the explicit bridges (6)--(9) under
the complete physical terminal-top law.  It is an equivalence, not yet a
proof of either side.

## 4. Explicit consequence of the #743 supplier

The sufficient estimate in #743 is $x(2t_b)\le1/16$.  Equations (6)--(7)
then give

$$
 \mathbb E_{2t_b}g_*\ge{16\over17}.
$$

For a variable in $[0,1]$ with mean at least $16/17$, the elementary bound
$\mathbb P\{g_*\ge1/2\}\ge
(16/17-1/2)/(1-1/2)=15/17$ yields the concrete implication

$$
 \boxed{\mathbb P_{2t_b}\{\sigma_{\min}(\mathcal A_{2t_b})^2
                    \ge1/2\}\ge15/17.}                         \tag{10}
$$

The strength $2t_b$ is the same auxiliary evaluation of the physical source
polynomial used in #743, not a second blocking law or soft probe.  At the
actual strength $t_b$, any proved constants $p,\delta$ in statement 2 close
the fixed-resolution scalar terminal normalization directly through (8),
without first proving the stronger $1/16$ excess estimate.

The one-power prediction identity, including the variance of discarded
conditional means, may therefore target $g_*$ or a bounded Lipschitz
minorant.  The translated $\beta^{-3/50}$ gain may be invoked only after a
source-preserving prediction/remainder inequality is proved for that
quantity in the same top law; it does not apply automatically to the
nonsmooth gap event.  Under such an inequality, a persistent bad-gap
contribution must still carry at least $\beta^{3/50}$ cyclic growth at fixed
relative strength.

This note proves (2), (6) and the equivalence (8)--(9).  It supplies no
positive constants $p,\delta$ for the interacting law.  The extensive
clipped-pressure estimate, #744's finite fine-mark comparison and a
restricted or finite-volume gap cannot be substituted.  No C14--C18
completion, coupled trajectory, interacting limit, ledger or score change
is claimed.

Signed by OpenAI Codex GPT-6 `/root` under Li Botao.
