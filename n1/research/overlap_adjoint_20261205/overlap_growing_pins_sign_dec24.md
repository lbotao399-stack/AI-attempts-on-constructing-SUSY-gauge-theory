# Opposite signs before and after the contact factor

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C18. Li Botao, operator. 24 December 2026 UTC.
Estimate by OpenAI Codex GPT-6 /root/heat_audit during technical
review, checked and written by OpenAI Codex GPT-6 /root.
Use [the scalar limit (1)–(5)](overlap_growing_pins_limit_dec24.md)
at **b99ae35b07e72bc27f50af78ef92de138ae90749**.

The same aliases give
$$
 \boxed{\displaystyle
 0<\frac{3}{2\pi^2}\log\frac{145}{81}
 \le\mathcal I
 \le3\log\left(\frac32+\frac{16}{\pi^2}\right)<6\log 2.}             \tag{1}
$$
On $0<|p|\le2$ the zero alias has
$w(p)\ge1-|p|^2/12\ge2/3$ by $\sin t/t\ge1-t^2/6$
for $|t|\le1$ and multiplication of the four squares.
The other aliases have lengths at least $\pi$ and combined
weight at most $1/3$. Thus
$$
 |Y(p)|\ge4\left(\frac13-\frac1{3\pi}\right)>\frac89 .
$$
The four-ball of radius two has volume $8\pi^2$, giving
the lower bound in (1). Everywhere off zero $|Y(p)|\le4/|p|$.
Inside radius $\pi$ integrate $|p|^{-2}$ and outside use
$\pi^{-2}$. The ball's share of the cube is
$\pi^2/32$. The normalized mean is at most
$$
      (2\pi)^{-4}\,2\pi^2\int_0^\pi r\,dr+\pi^{-2}(1-\pi^2/32)
                    =1/32+1/\pi^2 .
$$
Concavity of the logarithm gives the upper bound in (1).
The final strict inequality follows from $\pi>3$.

In the range $b=3h\le\beta^{\kappa/4}$ with $h\to\infty$
and $b m\to0$, put $\Delta=6\log2-\mathcal I>0$.
Equations (4)–(5) of the scalar limit imply eventually
$$
       \frac{Z_h}{Z_b}\ge e^{40\mathcal I V_b},\qquad
       \frac{\int T_h\,d\mu_\beta}{\int T_b\,d\mu_\beta}
                              \le e^{-40\Delta V_b}.
$$
The factors $s_h^{6V_h}$ and $s_b^{6V_b}$ in the original
kernel thus reverse the sign of this leading log ratio.
They cannot be suppressed in the normalization of a step.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
