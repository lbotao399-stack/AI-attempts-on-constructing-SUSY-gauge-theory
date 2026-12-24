# Summing the connected change along all actual gauge integrations

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint_overlap C14.2, C17 and C18.
Operator Li Botao. OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [inverse (1)–(4)](overlap_connected_inverse_dec24.md)
through **7689bc7d417081d5382f00eff58872cf94160c67**.
Use the original tower $\mathcal F_k$ of retained gauge products,
$0\le k\le J$, optionally followed by the trivial sigma-algebra.
Keep all the tags in the fixed list even when their level has
already been integrated. Use $\|\cdot\|_r$ for the weighted sum of
absolute scalar coefficients. One can keep each singular and
birth mark by assigning it any fixed complex value of modulus
at most one, multiplying the values on a list. Taking every
value one recovers the test without marks.

Write $\Delta Y_k=Y_k-Y_{k+1}$, omitting the last index from
difference sums. For $f=\log$ or $f(z)=z^{-1}$ take
$$
 \begin{aligned}
 X_k&=H_\theta^{(k)},\qquad Y_k=f(X_k),\\
 R_k&=\Delta Y_k-f'(X_{k+1})\Delta X_k .
 \end{aligned}
$$
For every fixed $p\ge2$ the following quantity is bounded by
$C_{p,R}$ independently of the number of steps:
$$
 \boxed{\displaystyle
 \left\|\max_k\|Y_k\|_r\right\|_{L^p}
 +\left\|\left(\sum_{\substack{k\\\mathrm{steps}}}
                       \|\Delta Y_k\|_r^2\right)^{1/2}\right\|_{L^p}
 +\left\|\sum_{\substack{k\\\mathrm{steps}}}\|R_k\|_r\right\|_{L^p}
 +\sum_{\substack{k\\\mathrm{steps}}}
     \mathbb E_m\|\mathbb E_m(\Delta Y_k\mid\mathcal F_{k+1})\|_r .} \tag{1}
$$
For $\partial_\theta Y,\partial_\theta R$ in the same expression
and also for the differences at $\theta=1,0$ the bound is
$C_{p,R}\beta^{-\epsilon/(4096p)}$. The differences of remainders
use the two original linear terms. Every result holds for the
parts of degrees $\ge n$ with the additional factor $2^{-n}$
and $2R$ in the constants. This removes the event and the
degree dependence of [the earlier connected estimates (3)–(4)](overlap_joint_fibers_dec24.md).

## 1. The linear estimates

A dot denotes $\partial_\theta$ and
$S(X)^2=\sum_{k\ \mathrm{steps}}\|\Delta X_k\|_r^2$.
Then uniformly on $[0,1]$,
$$
 \begin{aligned}
 \big\|\max_k\|X_k\|_r+S(X)\big\|_{L^p}&\le C_{p,R},\\
 \big\|\max_k\|\dot X_k\|_r+S(\dot X)\big\|_{L^p}
             &\le C_{p,R}\beta^{-\epsilon/(128p)} .                \tag{2}
 \end{aligned}
$$
For the derivative use the proof of inverse §2 **summed over
coefficients after taking their scalar norms**. Its $L^1$ bound
already has this form. The summed $L^{2p}$ bound has it by
[joint series (5)](overlap_joint_series_dec24.md), Cauchy
on the circle and the same factorial sum. Interpolate each
term and apply Hölder to the weighted sums. This gives the
right side of inverse (4) at the input in this summed norm.
For $X$ itself first sum at $\theta=0$ by joint series (5)
with $a/m$ dropped, then integrate the derivative. In reverse
order the actual conditional values are scalar martingales
coefficient by coefficient. Doob's and the discrete martingale
square function inequalities followed by Minkowski in step
square norm and $L^p$ prove (2), as in earlier estimates §1.
This argument does not use a square function inequality in
the space of measures on lists.

## 2. The reciprocal on every required segment

For $0\le t\le1$ set $X_{k,t}=X_{k+1}+t\Delta X_k$. Then
$$
                  \left\|\max_k\sup_{0\le t\le1}
                   \|X_{k,t}^{-1}\|_r\right\|_{L^p}\le C_{p,R}.     \tag{3}
$$
Indeed this is a conditional mixture with the convex combination
of the two adjacent conditional gauge probabilities, evaluated
at their respective actual conditioning values. In
[products §1](overlap_connected_products_dec24.md) each row
moment at this probability is bounded by the larger of the
two conditional row moments, and in §2 the probability of
$\mathcal B$ by the larger of the two conditional probabilities.
Those maxima were already used before taking any outer norm.
All coefficient majorants therefore hold simultaneously in
$k,t$, using conditional probability kernels on one common
full-measure set. This gives inverse (2) on the segments.
The derivative $\dot X_{k,t}$ is bounded by the endpoint
maximum, so the argument of inverse §2 using (2) here proves
(3) with the same uniformity. In particular the maximum cannot
be inferred just by interpolating two endpoint reciprocals.

## 3. The nonlinear estimates

Put $M=1+\max_k\sup_t\|X_{k,t}^{-1}\|_r$ and $L=\max_k\|\dot X_k\|_r$.
Each derivative $f^{(j)}(X_{k,t})$, $1\le j\le3$, has norm at
most $6M^{j+1}$. By integration on the segment in this even
algebra,
$$
 \begin{aligned}
 \Delta Y_k&=\int_0^1 f'(X_{k,t})\Delta X_k\,dt,\\
 R_k&=\int_0^1(1-t)f''(X_{k,t})(\Delta X_k)^2\,dt .
 \end{aligned}
$$
Consequently
$$
 \begin{aligned}
 S(Y)&\le 6M^2 S(X),&
 \sum_{k\ \mathrm{steps}}\|R_k\|_r&\le 3M^3 S(X)^2,\\
 S(\dot Y)&\le 6M^3\big(L S(X)+ S(\dot X)\big),\\
 \sum_{k\ \mathrm{steps}}\|\dot R_k\|_r
       &\le 6M^4\big(L S(X)^2+S(X)S(\dot X)\big).
 \end{aligned}
$$
The final two bounds follow by differentiating the integrands
and using Cauchy–Schwarz in the step sum. The maximal terms are
in inverse (1). Both $\Delta X_k$ and $\Delta\dot X_k$ have
zero conditional mean given $\mathcal F_{k+1}$, so the last
term of (1), also after differentiation, is bounded by the
corresponding mean sum of remainders. Apply Hölder at $8p$
on the factors in these products and use (2)–(3).
This suffices for the claimed exponents. Integration in
$\theta$ gives the difference bound. Doubling radii gives
the tail. All statements are uniform in finite exhaustion.

When $H_0$ is measurable throughout a part of the tower its
logarithm there reduces to the exact two quadratic source
blocks. Else its logarithm is kept inside (1). The result
allows all earlier elementary insertions and shared noise.
The norm is a vacuum moment and the increments refer to
the scalar marked evaluations specified above. No bound
on the sum of variations of changes of moving point masses
or on derivatives at arbitrary coarse links follows.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
