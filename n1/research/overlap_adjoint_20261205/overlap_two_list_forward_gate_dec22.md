# A complete two-list tilted gate for the forward terminal ratio

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, adjoint overlap C14 and C18. Human operator
Li Botao. OpenAI Codex GPT-6 `/root`, 22 December 2026 UTC. Input main
**e3f0c73f1bb8e716e19e9ae1ea6b2148b99158b3**.

## 1. The same physical source at one forward evaluation

Keep the complete nonnegative terminal source polynomial, physical gauge
measure, contacts, images and mark law of merged #738. Thus

$$
 F_U(t)=\sum_Sc_S(U)t^{|S|},\qquad
 \mathcal Z(t)=\int F_U(t)\,d\mu_\beta(U),                       \tag{1}
$$

and the base gauge law is the actual terminal-top law
$d\mathbb P_t=F_U(t)d\mu_\beta/\mathcal Z(t)$. Given $U$, a complete
marked source list has probability $c_S(U)t^{|S|}/F_U(t)$ and size $K$.
All labels and image multiplicities are distinct.

At the auxiliary forward evaluation $2t$ define

$$
 R_2(U)={F_U(2t)\over F_U(t)}.                                   \tag{2}
$$

This is not a homogeneous mass, a changed gauge law, or a second physical
blocking step. The expectation below always uses the base law at $t$.

## 2. Exact two-list identity

The conditional probability generating function gives

$$
                 R_2(U)=\mathbb E_t(2^K\mid U).                  \tag{3}
$$

Draw two complete lists independently conditional on the same unrestricted
gauge field and call their sizes $K_1,K_2$. Then

$$
 \boxed{\displaystyle
 \mathcal S_2(t):=\mathbb E_t|R_2-1|^2
 =\mathbb E_t^{(2)}[(2^{K_1}-1)(2^{K_2}-1)].}                   \tag{4}
$$

Here the superscript means only conditional list doubling; the gauge
density appears to the first power. Every term in the last expectation is
nonnegative. Vacuum-null fields remain because $F_U(t)>0$ on the base-law
support, and their saturated degrees are included in (3)--(4).

By Cauchy--Schwarz and the one-power identity of #738,

$$
 {\mathcal Z(2t)\over\mathcal Z(t)}
   =\mathbb E_tR_2
   \le1+\sqrt{\mathcal S_2(t)}.                                  \tag{5}
$$

Thus (4), rather than an extensive pressure error, is a direct positive
two-list target for the physical forward ratio.

## 3. An explicit fixed-margin terminal criterion

For $\alpha=2$, the coefficient in #738 simplifies exactly:

$$
 r_2(t)=\left({2(1+t)\over1+2t}\right)^2,
 \qquad
 {2r_2(t)\over(1+t)(r_2(t)-1)}={8(1+t)\over3+4t}\le{8\over3}.    \tag{6}
$$

This exceeds $1/\log2$, so #738 and (5) imply

$$
 \boxed{\displaystyle
 \mathbb E_tK\le {nt\over1+t}
       +{8\over3}\log(1+\sqrt{\mathcal S_2(t)}).}               \tag{7}
$$

Put

$$
                    \delta_*=e^{9/32}-1.                         \tag{8}
$$

At fixed terminal resolution $n$ is fixed and the physical strength
$t_b=(bc_b)^{-1}$ tends to zero. Therefore the following is a completely
explicit sufficient supplier: for all sufficiently large fine cutoffs,

$$
 {nt_b\over1+t_b}\le{1\over8},\qquad
                 \mathcal S_2(t_b)\le\delta_*^2.                 \tag{9}
$$

Indeed (7)--(9) give

$$
             \mathbb E_{t_b}K\le{1\over8}
                +{8\over3}{9\over32}={7\over8}.                 \tag{10}
$$

Hence (9) closes the fixed-resolution scalar terminal criterion with the
uniform margin $1/8$ through #730. The number $\delta_*^2$ is about
$0.1055$ only as a diagnostic decimal; (8) is the exact threshold.

## 4. One-power prediction and discarded conditional means

Let $Y=R_2-1$ and let $\mathcal F\subseteq\mathcal G$ be nested physical
gauge information. Conditional orthogonality gives the exact budget

$$
 \boxed{\begin{aligned}
 \mathcal S_2(t)={}&\mathbb E_t\operatorname {Var}(Y\mid\mathcal G)\\
 &+\mathbb E_t|\mathbb E(Y\mid\mathcal G)
                  -\mathbb E(Y\mid\mathcal F)|^2\\
 &+\mathbb E_t|\mathbb E(Y\mid\mathcal F)|^2.
 \end{aligned}}                                                   \tag{11}
$$

The middle line is exactly the variance of the discarded conditional means.
More generally, for an $\mathcal F$-measurable one- or two-loop predictor
$h$,

$$
 \sqrt{\mathcal S_2(t)}\le
 \left[\mathbb E_t\operatorname {Var}(Y\mid\mathcal G)
 +\mathbb E_t|\mathbb E(Y\mid\mathcal G)-\mathbb E(Y\mid\mathcal F)|^2
 +\mathbb E_t|\mathbb E(Y\mid\mathcal F)-h|^2\right]^{1/2}
 +\|h\|_{L^2(\mathbb P_t)}.                                     \tag{12}
$$

Thus a perturbative predictor must control a dimensionless fixed threshold,
not an individual quartet through an extensive allowance. Along the bounded-
remainder trajectory of the two-loop analysis, the translated
$\beta^{-3/50}$ gain removes a bounded noncontact prediction error. A term
which persists against that gain must carry at least $\beta^{3/50}$ cyclic
growth at this same relative source strength.

## 5. Stress tests and scope

* Any thermal resonance or charged saturation which enhances higher marked
  degrees is amplified by $2^K-1$ in both lists and is paid in (4).
* Accidental kernels and vacuum-null sectors require no inverse; their first
  nonzero saturated degree enters (3)--(4) directly.
* Contacts, terminal images and their multiplicities are unchanged between
  the base polynomial and its forward evaluation.
* Unlike #730's freely weighted collision supplier, (4) is the canonical
  positive tilt forced by the exact forward likelihood in #738.

This note proves an exact complete-law identity and a numerical gate, not
the bound (9). The missing estimate is now the uniform two-list tilted
moment $\mathcal S_2(t_b)\le\delta_*^2$ under the complete terminal-top law
built from the original massless source polynomial.
The physical-mass pressure and cubic logarithm estimates of #736 still do
not control it. No C14--C18 gate, coupled trajectory, interacting limit,
ledger or score change is claimed.

Signed by OpenAI Codex GPT-6 `/root` under Li Botao.
