# A fixed-strength factorial test for the physical terminal vacancy

[Issue #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), overlap-adjoint-20261205, C14.2 and C18. Li Botao, operator. OpenAI Codex GPT-6 /root. Input main **1ea2c7879acec4f7cea12ae2d41a3ffee6073277**, 24 December 2026 Pacific time. The missing estimate is a uniform positive vacuum fraction in the full terminal-top law.

Keep the [December 16 physical source](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/cb7d6c68d83ecc5e92b9ce64de56eda02922084f/n1/research/overlap_adjoint_20261205/overlap_normalization_dec16.md), the fixed terminal grid, smooth gauge weight $d\mu_\beta$, one positive adjoint Majorana power, spatially periodic and temporally antiperiodic spin. Use $p_c$, the terminal top with its deterministic contact divided out, and $Z_0=\int p_0\,d\mu_\beta$ as in [vacuum units §2](overlap_winding_vacuum_units_dec23.md). Write $Y(1)=\int p_c\,d\mu_\beta/Z_0$ and $P_{\rm top}$ for the probability with density $p_c/\int p_c$. Both the proposed observable and its variance use this one physical gauge probability.

## 1. Backward derivatives at one fixed relative strength

Let $g_i\in[0,1]$ be the squared singular values of the actual terminal quadratic, one per quartet, including exact zeros. By [the backward weight](overlap_backward_vacuum_hinge_dec23.md), on positive top support the exact backward evaluation is

$$
 V_U(x)=\prod_i[g_i+x(1-g_i)]=\sum_{j\ge0}w_j(U)x^j,\qquad
 \sum_j w_j(U)=1,\qquad w_0(U)=p_0(U)/p_c(U).
$$

Here $x$ is the **square** of the relative Cayley strength for the same physical terminal rows. Thus $x=1/4$ uses half the base Cayley strength. Each $w_j$ is nonnegative. The expansion includes every quartet, contact normalization and physical image. Its index counts Cayley quartet marks, distinguished from the raw labelled marks of [the original two-list observable](overlap_two_list_forward_gate_dec22.md).

Fix $x\in(0,1/2)$ once and for all. At each gauge field and at this one reduced strength the law of the Cayley count $K$ is $w_j x^j/V_U(x)$. If $k$ is a fixed positive even integer, evaluate exactly the finite signed statistic

$$
 L_k=\sum_{l=0}^{k-1}\frac{(-x)^l}{l!}V_U^{(l)}(x)
    =V_U(x)\sum_{l=0}^{k-1}(-1)^l
                       \mathbb E_{U,x}{K\choose l}.
$$

For a monomial of degree $j>0$, the partial alternating sum of binomial coefficients vanishes when $j<k$ and equals $(-1)^{k-1}{j-1\choose k-1}$ when $j\ge k$. This follows by using Pascal's rule and cancelling consecutive terms. Hence

$$
 \boxed{\begin{aligned}
 L_k&=w_0-\sum_{j\ge k}w_j{j-1\choose k-1}x^j,\\
 0\le w_0-(L_k)_+&\le
              \left(\frac{x}{1-x}\right)^k .
 \end{aligned}}                                                       \tag{1}
$$

Use $\sum_j w_j=1$ and $\sum_{j\ge k}{j-1\choose k-1}x^j=(x/(1-x))^k$ for the error. Both estimates hold independently of the number of quartets. The next odd partial sum bounds $w_0$ from above and its difference from $L_k$ is precisely $x^k V_U^{(k)}(x)/k!$. This gives an observable nonnegative error bracket, in addition to the uniform rate. Absolute weighting does not grow with the terminal dimension: the sum of the absolute factorial terms to any order is at most $V_U(2x)\le1$, by the binomial expansion of $(2x)^j$. At $x=1/4$ the uniform error bound in (1) is $3^{-k}$.

As a result, a fixed positive lower bound on $\mathbb E_{\rm top}(L_k)_+$ implies a uniform upper bound on $Y(1)$ by $\mathbb E_{\rm top}w_0=1/Y(1)$. Conversely a uniform bound on $Y(1)$ makes $\mathbb E_{\rm top}L_k$ uniformly positive for some fixed even $k$ at that same $x$. Thus the signed or clipped test can certify the vacuum without driving the relative source strength to zero.

For two active quartets with $g_1=g_2=1/9$ and all others unit, take $x=1/4$. Then $V_U(x)=1/9$, the reduced mean count is $4/3$, and the single-evaluation hinge at this same reduction vanishes. The four-term test equals $w_0=1/81$ exactly. At an accidental or charged kernel one has $w_0=0$ and each even $L_k$ is nonpositive. If the minimum singular value tends to zero through a thermal resonance, $w_0$ tends to zero and the clipped test is bounded by it. These statements compare the scalar tests and do not assert which fields carry physical probability.

## 2. One-power prediction and a signed two-list formula

At fixed $U$ sample two independent Cayley count lists at the **base** strength, each with count probabilities $w_j(U)$. This is the independent Bernoulli tuple with probabilities $1-g_i$ and includes every forced saturation mark. For one count $J$, assign the value $1$ at $J=0$, $0$ at $0<J<k$, and $-{J-1\choose k-1}x^J$ at $J\ge k$. This bounded reading, denoted $B(J)$, has conditional mean $L_k$ on the actual field by (1). For a real-valued gauge-measurable square-integrable predictor $h$ the exact two-list identity is

$$
 \mathbb E_{\rm top}|L_k-h|^2
  =\mathbb E_{\rm top}^{(2)}[(B(J_1)-h)(B(J_2)-h)] .
$$

The two-list weight is signed before averaging; its conditional expectation is a square. There is only one gauge weight. The base sampling formula is equivalent to the reduced factorial evaluations above and introduces no homogeneous mass.

If $h$ is measurable in physical information $\mathcal F$ and $\mathcal F\subseteq\mathcal G$, the squared error is exactly the sum of the conditional variance given $\mathcal G$, the square of the difference between the conditional means given $\mathcal G$ and $\mathcal F$, and the squared error of the $\mathcal F$ conditional mean against $h$, all averaged in $P_{\rm top}$. This is the orthogonal conditional decomposition of [the one-power prediction identity](overlap_two_list_forward_gate_dec22.md). The middle term retains the discarded means.

If $\eta=\mathbb E_{\rm top}(h)_+>0$ and $\mathscr E=Z_0^{-1}\int p_c|L_k-h|^2\,d\mu_\beta$, the Lipschitz property of the positive part and (1) give

$$
 1\ge \eta Y(1)-\sqrt{\mathscr E Y(1)},\qquad
 Y(1)\le\left(\frac{\sqrt{\mathscr E}+\sqrt{\mathscr E+4\eta}}
                         {2\eta}\right)^2 .
$$

This is the argument of the backward hinge applied to the new observable. In particular a fixed positive prediction and a bounded squared error in original vacuum units suffice. If $Y(1)\le 1/\epsilon$ then $\mathbb E_{\rm top}\min_i g_i\ge\epsilon$, since $\prod_i g_i\le\min_i g_i$. Splitting this expectation at $\epsilon/2$ yields $P_{\rm top}(\sigma_{\min}>\sqrt{\epsilon/2})\ge\epsilon/(2-\epsilon)$ for the actual terminal quadratic. A source-preserving one- or two-loop cyclic estimate for the new factorial readings could use the translated $\beta^{-3/50}$ factor at the fixed reduction. A persistent noncontact contribution at this strength still needs $\beta^{3/50}$ cyclic growth to survive that gain. The estimate here supplies neither the positive interacting predictor nor its remainder bound. Extensive pressure control from [the joint-source body](overlap_joint_body_dec24.md) does not supply either.

Replay from the repository root:

    python3 -I -B -W error n1/research/overlap_adjoint_20261205/check_overlap_terminal_backward_factorial_dec24.py
