# The size of the regular interaction along the increasing schedule

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input main **8650434429aefe368c251089f4e588d76568c45c**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center and zero angle. Keep the positive exponent,
fixed orientation, all saturations and original single denominator.
Use the hypotheses of the cited adjoint estimates, including those of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

* [Common §1](overlap_schedule_common_dec26.md)
  **c07cdcd69795530093b3566ba10ce8640ca61923**.
* [Step §§1–4](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Integration §§1, 4–6](overlap_order_integration_dec26.md)
  **b02b1eb09ca4622023ba5ec0ac1bf3cbfb7130e9**.
* [Reset §§2–3](overlap_occupied_reset_dec24.md)
  **24c9d1a2838b102f244d857bf10b0a29ab61f043**.
* [Wave §3](overlap_occupied_wave_dec24.md)
  **98e52052436fd601bd05b5449c38bdfced0c89c0**.
* [Breaking §1](overlap_schedule_breaking_dec26.md)
  **0992360b2935d173f30409d694a615f25f76e188**.


## 1. A bound at the actual coupling

Use the increasing schedule of Common (1)–(3).
At step $s+1\to s$ write $j=J_{s+1}$ for the
incoming index, $L=L(j)$ for the ratio and
$M_{0,s}=a_0/a_s$ for the ratio of spacings.
The reference inverse coupling is
$x_s=x+(11/(3\pi^2))\log M_{0,s}$. The weak
radius is $t_s=S_s/\sqrt{x_s}$ with
$S_s=\exp((\log\log x_s)^2)$. Write
$b_s=\lceil(\log x_s)^2\rceil$ for the length
parameter and $h_s$ for the slot weight of
Step (1).

**Proposition.** Let $E_s,K_s$ be the regular
and exceptional arrays in Step (5), $z_s$ the
actual wave parameter and $\Delta_s$ the change
in inverse coupling in Step (8). With the finite
choices below at each index, uniformly in position,
cutoff and period,
$$
 \begin{aligned}
  \|E_s\|+\|K_s\|+h_{s+1}^2|z_s|+t_s^2|\Delta_s|
          &\le S_s^{1/32}/x_s &&(0\le s<N),\\
  \|E_N\|+\|K_N\|&\le S_N^{1/32}/x_N .
 \end{aligned}                                                     \tag{1}
$$
The regular norm includes the entire residual
scalar interaction after the extractions of
Step, through $R_s=J_s+1$ derivatives, with
its reserved output covers and $P_s=J_s-2$
moments. The extracted scalar number $u_s$
and the classical action are outside this norm.
The exceptional bound uses the hit norm in
value. We use the exact trajectory of Common,
including the fitted couplings. No second
inversion or change of the short tests is needed.

Use $C_j$ for constants chosen before $L$,
including the finite neighboring orders of Step.
Constants $C'_j,c'_j>0$ may also use the ratios,
weights and rates fixed before the delays.
Write $y=x_{s+1}$, $g=y^{-1/2}$, and as in
Step let $p_s$ stand for a fixed polynomial
bound $C'_j(1+b_{s+1}+S_{s+1})^{C'_j}$,
allowing the finitely many products in one step.
We use Step (3)–(4) in the following form.
For fixed positive $\eta,\epsilon$ in a finite
list one may impose
$$
 \begin{split}
 C'_j(1+b_{s+1})^{C'_j}&\le S_s^\eta,\qquad
                  p_s g^{\epsilon}\le g^{\epsilon/2},\\
 g^{-C'_j}p_s\left(e^{-c'_j b_s}+
        e^{-c'_j S_s^2/(1+b_{s+1})^{C'_j}}\right)&\le g^{C'_j}.
 \end{split}                                                       \tag{2}
$$
Indeed with $u=\log\log x_s$ the logarithm
of the first left side is bounded by
$C(1+u)^{11/10}$ after Step (3), against
$\eta u^2$. The logarithm of $p_s$ is bounded
by $(1+u)^3$, against a fixed multiple of
$\exp u$. The two negative exponents in
the last line dominate $C'_j\log y+\log p_s$
with arbitrarily large fixed factor. Apply
this also to the preliminary step at $N$
with the continued reference. These are
finite delay requirements in Common §1.

## 2. Inheritance and wave

In Step §2, first set the wave variable to zero.
Let $F(0)$ denote the regular output before
readings, with the exponent $A$ reserved
in Step §3. Put $\eta=\|E_{s+1}\|$. The actual
input already belongs to the balls of Step (5).
Keeping the dependence on the distinguished
incoming array gives
$$
 \|F(0)\|_A\le
       (C_j/L+p_s g)\eta+
       C'_j(1+b_{s+1})^{C'_j}g^2+p_s g^3.                         \tag{3}
$$
Here and below enlarge the finite constants
to include the exponentially small terms.
In fact the single inherited term of Step §2
is linear. Its short constant and affine
cancellations cost $C_j/L$ on the scalar
and the projected pair, with the $L^4$
preimages already included. The estimates
on higher degrees have the unused slot gain
of Integration §4. The residual weak factors
in this linear bound multiply $\eta$ and are
put below $L^{-j-2}$ as in Step. In a
nonprincipal term containing $E_{s+1}$ mark
one occurrence, use its true norm, and bound
the remaining occurrences in the original
balls. This is the $p_s g\eta$ line of
Integration §1 and Step §2. A change involving
an exceptional input carries the forced
estimate of Step §2. The last two terms of
(3) are Step (6), including the gauge terms
and both occupied cumulants. In particular
no power of $S_s$ occurs on the $g^2$ term
before (2).

Write $h=h_{s+1}$ and $W^\chi_{q_{f,s}}$
for the spin reading of Step (7) at its actual
test frequency. The array $\mathcal D$ there
is the derivative of the flat transfer with
its two path placements. The fixed point
has $|z_s|\le g$ and $W^\chi_{q_{f,s}}(F(z_s))=0$.
Consequently (7) there gives
$$
 \begin{split}
 \left(1-C_j q_{f,s}-C_w h^{-2}p_s g\right)h^2 |z_s|
          &\le C_w\|F(0)\|_A,\\
 \|F(z_s)\|_A&\le\|F(0)\|_A+(C_jh^2+p_s g)|z_s| .
 \end{split}
$$
The parenthesis is at least $15/16$ by
Step §3. The regular cost of the two short
derivative copies in Wave §3 is at most
$2C_j\|F(z_s)\|_A$ by the mesh condition of
Step. Thus $h^2|z_s|$ and the regular array
size $\alpha$ after those copies are bounded
by $C_j\|F(0)\|_A$.

## 3. Scalar adjustment and induction

For the short clover coefficient $d_{\rm loc}$
and the sine adjustment $d_q$, Step §3 gives
$$
 \begin{split}
 |d_{\rm loc}|&\le C_j t_s^{-2}\alpha,\qquad
          (C_jt_s^2+C'_jt_s^3)|d_{\rm loc}|\le C_j\alpha,\\
 |d_q|&\le C_j t_s^{-2}(q_{g,s}+e^{-Am})\alpha,\qquad
           C_jt_s^2 e^{Am}|d_q|\le C_j\alpha ,
 \end{split}
$$
where $m=\lceil L(J_s)^{1/3}\rceil$ is the
**next** short cutoff. The constant removed
on a successful indicator is restored with
the opposite sign on its complement as in
Reset §2. All discrepancies from clipping,
including the spin attachments, keep the
original forced estimate by Step §3. For
this purpose its original bound with
$w_s=g t_s$ suffices. The absolute cost in
the hit norm after payment by the flags is
at most $p_s g^3$ by (2). This argument
uses no small ratio between the two readings.
With $\Delta_s=d_{\rm loc}-d_q$ we have bounded
the first left side of (1) by
$$
 (C_j/L+p_s g)\|E_{s+1}\|
       +C'_j(1+b_{s+1})^{C'_j}g^2+p_s g^3 .                      \tag{4}
$$
The coefficients on the inherited leading
term only used pre-ratio constants, including
the adjustments. Choose $C_j/L\le1/8$ as in
Breaking (1), and delay for $p_s g\le1/8$.
By (2) with exponent $1/64$ the last two
terms together are at most $S_s^{1/32}/(2x_s)$
after delay.

The preliminary display after Step (6)
multiplied by $w_N$ is bounded by
$p_N x_N^{-3/2}$, using (2) on the cut tail.
The price on every flagged site there has
exponent $-3 S_N^2/64+96\kappa$ for the
fixed collar slope $\kappa$. This proves
the second line of (1). Finally
$$
 \frac{d\log(S_s^{1/32}/x_s)}{d\log x_s}
       =-1+\frac{\log\log x_s}{16\log x_s}<0 .
$$
Induction in (4) proves (1), including steps
where the orders change. The estimate is on
the residual interaction at each level. A
product of the original error bounds over all
levels has not been taken.
