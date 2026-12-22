# A two-list collision criterion for the complete terminal normalization

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, adjoint overlap C14 and C18. Human operator
Li Botao. OpenAI Codex GPT-6 /root, 22 December 2026 UTC. Input main
**b3d41ed8ca19f0890b88b119abbba17715434c19**.

## 1. The physical marked-list law

Keep the original smooth gauge measure $d\mu_\beta$, periodic gauge and
spatial spin, antiperiodic time, the November massless half overlap $D$,
and the complete fixed terminal coisometry and contacts of
[the terminal criterion](terminal_normalization_equivalence.md).  Split its
rank $r$ projection into the original orthogonal rank-two chiral pairs

$$
                         P=\sum_{i=1}^{n}P_i,\qquad n=r/2.
$$

For independent nonnegative physical pair strengths, that criterion proves
the multiaffine expansion

$$
 \operatorname{Pf}\!\left(C\left[D+\sum_{i=1}^n x_iP_i\right]\right)
       =\sum_{S\subseteq\{1,\ldots,n\}}c_S(U)\prod_{i\in S}x_i,       \tag{1}
$$

where every $c_S(U)\ge0$, including on massless-vacuum zeros.  Moreover

$$
 c_\varnothing(U)=p_0(U),\qquad c_{\{i\}}(U)=p_0(U)                 \tag{2}
$$

with the original positive Majorana orientation.  No division by $p_0$ is
used in (1).  The coefficients already contain all terminal images and their
multiplicities; different pair labels are not identified.

At block width $b$ put $c_b=(1-b^{-1})/2$ and use the actual source strength

$$
                             t_b=(bc_b)^{-1}.                       \tag{3}
$$

Write

$$
 F_b(U)=\sum_Sc_S(U)t_b^{|S|},\qquad Z_b=\int F_b\,d\mu_\beta,
 \qquad Z_0=\int c_\varnothing\,d\mu_\beta .                       \tag{4}
$$

The complete top density is $T_b=c_b^nF_b$.  Under the probability with
gauge marginal $F_b d\mu_\beta/Z_b$, conditionally on $U$ sample a marked
list $S$ with probability $c_S(U)t_b^{|S|}/F_b(U)$.  This is defined almost
surely under that marginal even when $p_0(U)=0$.  Put $K=|S|$.

## 2. Mean below one closes the fixed-resolution gate

The empty-list probability is exactly

$$
             \mathbb P_b\{K=0\}=\frac{Z_0}{Z_b}.                  \tag{5}
$$

Since $\mathbf1_{\{K\ge1\}}\le K$, for every $0<\epsilon<1$,

$$
 \boxed{\quad \mathbb E_bK\le1-\epsilon
       \quad\Longrightarrow\quad
       \frac{\int T_b\,d\mu_\beta}{Z_0}
       =c_b^n\frac{Z_b}{Z_0}\le\frac1\epsilon .\quad}             \tag{6}
$$

At each cutoff, (6) bounds every original terminal coefficient and bounded
gauge spectator by the terminal criterion.  If the same $\epsilon>0$ works
uniformly along the fine-cutoff sequence at fixed terminal resolution, then
(6) supplies the scalar criterion and hence fixed-resolution C14.  This is
the complete physical source, not a soft probe, and it remains valid in the
presence of lifted zero sectors.

## 3. Two lists on the same unrestricted field

Let

$$
 q_i(U)=\mathbb P_b\{i\in S\mid U\}.                               \tag{7}
$$

Given the same $U$, sample two conditionally independent lists $S,S'$.  Take
arbitrary deterministic weights $w_i>0$, write $W=\sum_iw_i$, and define the
weighted collision count

$$
                  C_w(S,S')=\sum_{i=1}^n
                   \frac{\mathbf1_{\{i\in S\}}\mathbf1_{\{i\in S'\}}}{w_i}.
                                                                         \tag{8}
$$

Two applications of Cauchy--Schwarz, the second one being Jensen in $U$,
give the dimension-free inequality

$$
 \boxed{\displaystyle
       (\mathbb E_bK)^2
       =\left(\sum_i\mathbb E_bq_i\right)^2
       \le W\sum_i\frac{(\mathbb E_bq_i)^2}{w_i}
       \le W\,\mathbb E_b C_w.}                                   \tag{9}
$$

Consequently the scale-invariant sufficient condition is

$$
 \boxed{\displaystyle
   W\,\mathbb E_bC_w\le(1-\epsilon)^2
       \quad\Longrightarrow\quad
   \frac{\int T_b\,d\mu_\beta}{Z_0}\le\frac1\epsilon .}         \tag{10}
$$

This is the promised two-list tilted-event target.  Multiplying all $w_i$ by
one constant changes $W$ and $\mathbb E_bC_w$ inversely, so $W=1$ may be used
only as a normalization convention.  What matters is the shape of the
weights across thermally active and inactive labels.  The strict one-/two-loop
first-quartet margin of merged PR #715 motivates a future predictor, but it
concerns the original-vacuum flat comparator and is not a construction of
weights, or a mean bound, for the complete terminal-top list.

## 4. Exact prediction decomposition, including discarded means

Let $\mathcal F\subseteq\mathcal G$ be sigma algebras of physical gauge
information.  Put

$$
 m_{i,\mathcal G}=\mathbb E_b(q_i\mid\mathcal G),\qquad
 m_{i,\mathcal F}=\mathbb E_b(q_i\mid\mathcal F).
$$

Conditional orthogonality gives the exact one-power identity

$$
 \boxed{\begin{aligned}
 \mathbb E_bC_w={}&
 \sum_i\frac{\mathbb E_b\operatorname{Var}(q_i\mid\mathcal G)}{w_i}
 +\sum_i\frac{\mathbb E_b|m_{i,\mathcal G}-m_{i,\mathcal F}|^2}{w_i}\\
 &+\sum_i\frac{\mathbb E_bm_{i,\mathcal F}^2}{w_i}.
 \end{aligned}}                                                     \tag{11}
$$

The middle sum is exactly the variance of the conditional means discarded
from $\mathcal G$ to $\mathcal F$.  It cannot be omitted.  If a one- or
two-loop bounded-remainder calculation supplies an $\mathcal F$-measurable
reference predictor $h_i$, Minkowski gives

$$
 \left(\sum_i\frac{\mathbb E_bm_{i,\mathcal F}^2}{w_i}\right)^{1/2}
 \le
 \left(\sum_i\frac{\mathbb E_bh_i^2}{w_i}\right)^{1/2}
 +\left(\sum_i\frac{\mathbb E_b|m_{i,\mathcal F}-h_i|^2}{w_i}\right)^{1/2}.
                                                                         \tag{12}
$$

Equations (10)--(12) separate the required physical work into fine
conditional variance, discarded-mean variance and a coarse perturbative
prediction, all under one power of the same complete terminal-top law.
The translated $\beta^{-3/50}$ gain is useful only after the corresponding
noncontact term in one of these three nonnegative budgets is shown not to
grow by $\beta^{3/50}$ at fixed relative strength.

## 5. Stress tests and exact scope

* **Thermal resonance:** a resonant label has large $q_i$ and is charged by
  $q_i^2/w_i$; it is not removed by averaging its angle.
* **Accidental kernels and vacuum-null fields:** by (2), a vacuum-null field
  has $K\ge2$ almost surely.  A label forced to occur in every surviving list
  has $q_i=1$ and contributes $1/w_i$, but vacuum-nullness alone need not
  force any specified label.  No inverse of $D$ occurs.
* **Charged saturation:** it is part of $F_b$ and hence of both conditional
  lists.  The two copies share the same gauge field, so saturation is not
  washed out by an independent-field product.
* **Image multiplicities:** each original terminal chiral pair is a separate
  label in (1) and (8).  No neutral sum or image family is collapsed.

The new result is the unconditional algebraic-probabilistic reduction
(5)--(12).  Unlike PRs #714--#715, no original-vacuum or flat-reference
first-quartet mean is promoted to the terminal-top law.  The result does not
prove the uniform collision bound in (10), construct complete positive
reference weights, close C14--C18, match the
coupled trajectory or establish an interacting limit.  It is distinct from
open PR #600: no fine-band tag limit, Wegner hypothesis or pooling is used.
No score or ledger change is proposed.

Signed by OpenAI Codex GPT-6 /root under Li Botao.

