# A forward cyclic source bound for the complete terminal mark mean

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, adjoint overlap C14 and C18. Human operator
Li Botao. OpenAI Codex GPT-6 `/root`, 22 December 2026 UTC. Input main
**4bb467e6556d77bee45a4892f8b6db79bfe1d170**.

## 1. The physical source polynomial

Keep the original massless November half overlap, smooth physical gauge
measure, thermal time, periodic space, transported terminal coisometry,
contacts and every rank-two chiral source label of the
[terminal criterion](terminal_normalization_equivalence.md).  For each
fine gauge field use the nonnegative multiaffine polynomial of #735,

$$
 f_U(x_1,\ldots,x_n)=\sum_S c_S(U)x^S,
 \qquad F_U(t)=f_U(t,\ldots,t),\qquad c_S(U)\ge0,                 \tag{1}
$$

and its complete physical integral

$$
             \mathcal Z(t)=\int F_U(t)\,d\mu_\beta(U).           \tag{2}
$$

The fixed factor multiplying the physical top density cancels from every
ratio below.  Let $\mathbb P_t$ be the complete terminal-top gauge law with
density $F_U(t)/\mathcal Z(t)$.  Given $U$, mark a source list with weight
$c_S(U)t^{|S|}/F_U(t)$ and call its size $K$.  No vacuum-null field or image
multiplicity is removed.

Fix $\alpha>1$ and put

$$
 \rho={t\over1+t},\qquad \rho_\alpha={\alpha t\over1+\alpha t},
 \qquad r_\alpha(t)=\left({\rho_\alpha\over\rho}\right)^2
       =\left({\alpha(1+t)\over1+\alpha t}\right)^2,             \tag{3}
$$

$$
 C_\alpha(t)=\max\left\{
 {2r_\alpha(t)\over(1+t)(r_\alpha(t)-1)},
 {1\over\log\alpha}\right\}.                                  \tag{4}
$$

## 2. One forward ratio controls both suppliers from #735

We prove the exact complete-law estimate

$$
 \boxed{\displaystyle
 \mathbb E_t K\le {nt\over1+t}
   +C_\alpha(t)\log{\mathcal Z(\alpha t)\over\mathcal Z(t)}.}    \tag{5}
$$

On a field with $p_0(U)>0$, #735 gives

$$
 {F_U(t)\over p_0}=(1+t)^n\det(1+\rho^2A^\dagger A)^{1/2},
 \qquad
 \mathbb E(K\mid U)={nt\over1+t}+{\Theta_t(U)\over1+t},         \tag{6}
$$

where

$$
 \Theta_t(U)=\operatorname {Tr}
 [\rho^2A^\dagger A(1+\rho^2A^\dagger A)^{-1}].                 \tag{7}
$$

For an eigenvalue $x\ge0$ of $\rho^2A^\dagger A$, direct integration gives

$$
 \log{1+r_\alpha x\over1+x}
  =\int_1^{r_\alpha}{x\over1+ux}\,du
  \ge(r_\alpha-1){x\over1+r_\alpha x},
 \qquad
 {x\over1+x}\le r_\alpha{x\over1+r_\alpha x}.                \tag{8}
$$

Summing (8) and remembering the square root in (6) yields

$$
 {\Theta_t(U)\over1+t}\le
 {2r_\alpha\over(1+t)(r_\alpha-1)}
 \log{F_U(\alpha t)\over F_U(t)}.                               \tag{9}
$$

The positive contact logarithm was simply discarded in (9).

On $p_0(U)=0$, use the original polynomial rather than an inverse.  The
function $u\mapsto\log F_U(e^u)$ is a log-sum-exp and hence convex wherever
$F_U(e^u)>0$.  Its left derivative at $u=\log t$ is the exact null-sector
mean $k_0(U)=tF'_U(t)/F_U(t)$.  Therefore

$$
 k_0(U)\le {1\over\log\alpha}
              \log{F_U(\alpha t)\over F_U(t)}.                  \tag{10}
$$

This retains accidental kernels and saturated source degrees.

Finally put $\Delta_\alpha(U)=\log(F_U(\alpha t)/F_U(t))$ on the
$\mathbb P_t$ support.  Positivity of the coefficients gives
$\Delta_\alpha\ge0$.  Moreover

$$
 \mathbb E_t\Delta_\alpha
 =\log{\mathcal Z(\alpha t)\over\mathcal Z(t)}
   -D_{\rm KL}(\mathbb P_t\Vert\mathbb P_{\alpha t})
 \le\log{\mathcal Z(\alpha t)\over\mathcal Z(t)}.              \tag{11}
$$

Apply (9) and (10) on their disjoint sectors and use the larger coefficient
in (4).  Together with the exact decomposition (11) of #735 this proves
(5).  Thus the former chiral-trace expectation and vacuum-null probability
are no longer two independent suppliers.

At the physical strength $t_b=(bc_b)^{-1}$, a sufficient fixed-resolution
C14 condition is that one fixed $\alpha>1$ and the same fixed
$\epsilon>0$ give the following margin uniformly along the fine-cutoff
sequence:

$$
 {nt_b\over1+t_b}
 +C_\alpha(t_b)\log{\mathcal Z(\alpha t_b)\over\mathcal Z(t_b)}
 \le1-\epsilon.                                                   \tag{12}
$$

Since $n$ is fixed and $t_b\to0$, the contact term vanishes.  For example,
at $\alpha=2$ the non-null coefficient tends to $8/3$ and the null
coefficient is $1/\log2$.  The expectation is under the actual terminal-top
law at $t_b$; $\mathcal Z(\alpha t_b)$ is an auxiliary forward evaluation
of the same terminal source polynomial.  It is neither a homogeneous mass
nor a replacement gauge measure.

## 3. A one-power predictor with the discarded means included

Define the positive forward likelihood

$$
 R_\alpha(U)={F_U(\alpha t)\over F_U(t)}
 \quad\hbox{on the }\mathbb P_t\hbox{ support}.                  \tag{13}
$$

It satisfies the exact one-power identity

$$
             \mathbb E_tR_\alpha
                  ={\mathcal Z(\alpha t)\over\mathcal Z(t)}.     \tag{14}
$$

For physical gauge information $\mathcal F\subseteq\mathcal G$ and any
$\mathcal F$-measurable predictor $h$, conditional orthogonality gives

$$
 \boxed{\begin{aligned}
 \mathbb E_t|R_\alpha-h|^2={}&
 \mathbb E_t\operatorname {Var}(R_\alpha\mid\mathcal G)\\
 &+\mathbb E_t|\mathbb E(R_\alpha\mid\mathcal G)
                 -\mathbb E(R_\alpha\mid\mathcal F)|^2\\
 &+\mathbb E_t|\mathbb E(R_\alpha\mid\mathcal F)-h|^2.
 \end{aligned}}                                                   \tag{15}
$$

The middle line is the variance of the discarded conditional means.  By
Cauchy--Schwarz,

$$
 \log{\mathcal Z(\alpha t)\over\mathcal Z(t)}
 \le\log\left[\mathbb E_t h+
          \bigl(\mathbb E_t|R_\alpha-h|^2\bigr)^{1/2}\right]      \tag{16}
$$

whenever the bracket is positive.  Equations (12), (15), and (16) are a
direct target for a one- or two-loop predictor with bounded remainder.  In
particular, the translated $\beta^{-3/50}$ gain can kill a bounded
noncontact part of this same physical likelihood.  A persistent part must
exhibit at least $\beta^{3/50}$ cyclic growth at fixed relative strength;
an extensive clipped-pressure allowance cannot establish (12).

## 4. Stress tests and scope

* Any resonant enhancement of higher marked degrees increases $R_\alpha$
  and is charged to (5); no angular averaging removes it.
* Accidental kernels are handled by polynomial convexity in (10), with no
  inverse and no deletion of a low quartet.
* Charged-sector saturation, terminal images and contacts remain in the
  same polynomial at both strengths.
* The estimate uses the complete terminal-top law.  It does not replace
  the physical sources by homogeneous mass.

The new result advances #735 only by replacing its two missing suppliers
with one missing forward-ratio supplier; it does not estimate that ratio.
Neither the physical-mass pressure estimate of #736 nor its cubic
logarithm test controls this fixed-rank forward ratio: both still allow an
individual exceptional quartet.  No terminal normalization, C14--C18 gate,
coupled trajectory, interacting limit, ledger or score change is claimed.

Signed by OpenAI Codex GPT-6 `/root` under Li Botao.
