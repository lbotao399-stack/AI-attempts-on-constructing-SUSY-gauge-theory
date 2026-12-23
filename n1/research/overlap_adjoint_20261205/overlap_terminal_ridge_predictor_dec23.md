# Canonical chiral ridge predictor for the unrestricted terminal gap

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, adjoint overlap C14 and C18. Human operator
Li Botao. OpenAI Codex GPT-6 `/root`, 23 December 2026 UTC. Input main
**3e813200599f74b38cd1cbbc66066beef3bc58f2**.

## 1. Conditional chiral mean

Keep the actual terminal response $\mathcal A=\mathcal A_{t_b}$ and complete
physical terminal-top law of merged #749--#751.  Let $\mathcal F$ be physical
gauge information retained before blocking and define

$$
 M=\mathbb E(\mathcal A\mid\mathcal F),
 \qquad R={M+M^*\over2}.
$$

The exact chiral circle identity, valid inside every fixed physical
conditioning, gives

$$
 R=\mathbb E(\mathcal A\mathcal A^*\mid\mathcal F)
  =\mathbb E(\mathcal A^*\mathcal A\mid\mathcal F),
 \qquad MM^*\le R,\qquad0\le R\le1.                              \tag{1}
$$

Thus the complete conditional second moment, including null and charged
sectors, is already determined by the single conditional mean $M$.

## 2. The ridge predictor and its exact loss

Fix $0<\lambda\le1/4$ and put

$$
 B_\lambda=M^*(R+\lambda1)^{-1}.                                \tag{2}
$$

This is exactly the ridge predictor already introduced in §3 of
`overlap_terminal_prediction_dec16.md`, where its norm and conditional loss
formula were proved.  It is $\mathcal F$-measurable and uses the actual
source law.  The new step below evaluates that existing loss against the
#751/#749 gap gate, then adds the explicit discarded-mean and loop-stability
interfaces.
From $MM^*\le R$,

$$
 \|B_\lambda\|_{\rm op}^2
 \le\sup_{0\le s\le1}{s\over(s+\lambda)^2}
 \le{1\over4\lambda}.                                          \tag{3}
$$

The conditional one-power loss is computed without an additional moment:

$$
 \begin{aligned}
 \mathbb E[(1-B_\lambda\mathcal A)(1-B_\lambda\mathcal A)^*
             \mid\mathcal F]
 ={}&1-M^*(R+\lambda)^{-1}M\\
 &-\lambda M^*(R+\lambda)^{-2}M .
 \end{aligned}                                                   \tag{4}
$$

Define the nonnegative scalar

$$
 \Phi_\lambda=\mathbb E\operatorname{Tr}\left[
 1-M^*(R+\lambda)^{-1}M
 -\lambda M^*(R+\lambda)^{-2}M\right].                          \tag{5}
$$

Then $\Phi_\lambda$ is exactly the residual $R(B_\lambda)$ of #751.
It is not a soft-probe expectation or a separate comparison law.

## 3. Direct gap and normalization gate

Apply #751 (6) with $L=(2\sqrt\lambda)^{-1}$.  The threshold
$1/(4L^2)$ is exactly $\lambda$.  Therefore

$$
 \boxed{\Phi_\lambda<{1\over4}
 \quad\Longrightarrow\quad
 \mathbb P_{t_b}\{\sigma_{\min}(\mathcal A)^2\ge\lambda\}
       \ge1-4\Phi_\lambda.}                                    \tag{6}
$$

If $M_0$ is the fixed number of possible Kramers representatives of #749,
then

$$
 \boxed{{\mathcal Z(t_b)\over Q(t_b)}
       \le {\lambda^{-M_0}\over1-4\Phi_\lambda}.}               \tag{7}
$$

This is a single explicit scalar supplier in the original physical top law.
Unlike the generic bounded predictor in #751, both its norm and its full
one-power loss are fixed by the conditional chiral mean.

## 4. Discarded means remain inside the scalar

For any finer physical information $\mathcal F\subseteq\mathcal G$, write
$M_{\mathcal G}=\mathbb E(\mathcal A\mid\mathcal G)$.  Substitution of
$B_\lambda$ into #751 (7) gives

$$
 \begin{aligned}
 \Phi_\lambda={}&
 \mathbb E\|B_\lambda(\mathcal A-M_{\mathcal G})\|_{\rm HS}^2\\
 &+\mathbb E\|B_\lambda(M_{\mathcal G}-M)\|_{\rm HS}^2\\
 &+\mathbb E\|1-B_\lambda M\|_{\rm HS}^2 .                    \tag{8}
 \end{aligned}
$$

The second line is the weighted variance of discarded conditional means.
Equation (5) resums all three nonnegative terms through the circle identity;
it does not omit that variance.

## 5. Source-preserving loop approximation

The scalar in (5) has a stable fixed-dimensional perturbative interface.
Let $d$ be the fixed terminal matrix dimension.  Suppose an
$\mathcal F$-measurable one- or two-loop mean $M_{\rm loop}$ is a contraction
with nonnegative Hermitian part and

$$
 \epsilon^2=\mathbb E\|M-M_{\rm loop}\|_{\rm HS}^2.
$$

Define $\Phi_\lambda(M_{\rm loop})$ by the same expression (5), with
$R_{\rm loop}=\operatorname{Re}M_{\rm loop}$.  Resolvent identities and
$\|(R+\lambda)^{-1}\|_{\rm op}\le\lambda^{-1}$ give the explicit bound

$$
 \boxed{|\Phi_\lambda-\Phi_\lambda(M_{\rm loop})|
 \le\left({4\sqrt d\over\lambda}+{3d\over\lambda^2}\right)
 \epsilon.}                                                       \tag{9}
$$

For completeness, split each of the two quadratic trace terms by replacing
the two outer means one at a time and then replace the resolvent.  The outer
changes cost at most $2\sqrt d\,\epsilon/\lambda$ for each combined pair.
The first resolvent change costs at most $d\epsilon/\lambda^2$; after the
prefactor $\lambda$, the squared-resolvent change costs at most
$2d\epsilon/\lambda^2$.  Cauchy--Schwarz converts the mean Hilbert--Schmidt
error to $\epsilon$, proving (9).

Consequently a source-preserving theorem proving

$$
 \Phi_\lambda(M_{\rm loop})
 +\left({4\sqrt d\over\lambda}+{3d\over\lambda^2}\right)
 C\beta^{-3/50}<{1\over4}                                      \tag{10}
$$

would close the fixed-resolution normalization through (6)--(7).  The
$\beta^{-3/50}$ term may be used only after proving the displayed bound on
the same conditional mean under the complete top law, including null
sectors.  Equation (10) is an interface, not a loop calculation or remainder
theorem established here.

Thermal resonance, accidental kernels and charged-sector saturation all
change the exact conditional mean $M$ and hence $\Phi_\lambda$; none is
deleted.  On a null singular direction every bounded predictor has residual
operator norm at least one, as in #751.  The independent-origin test of #753
is a distinct sufficient route and its unproved test-event probability is
not used here.

This note evaluates the existing canonical ridge predictor against the new
#751 gap gate and reduces its full one-power residual to the scalar (5).  It
does not prove
$\Phi_\lambda<1/4$, a loop approximation with the required margin, a coupled
trajectory, C14--C18, an interacting limit, ledger or score change.

Signed by OpenAI Codex GPT-6 `/root` under Li Botao.
