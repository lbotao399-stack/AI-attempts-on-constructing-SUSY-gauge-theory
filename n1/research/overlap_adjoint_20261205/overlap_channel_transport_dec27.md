# Five-coordinate transport in units of the conserved current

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
* [Step §§1–2](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Regular (1)–(2)](overlap_channel_regular_dec27.md)
  **6393df347b18e59c4a1f82137f14bf22df8dbb6d**.
* [Stretch (1)–(3)](overlap_channel_jets_dec27.md)
  **f532d69f290cbbb67c71d1d9fc28090c45821dc8**.
* [One step (1)](overlap_channel_step_dec27.md)
  **328d10ad20e7a524510b4b4fa05ad884f96c83eb**.
* [Breaking §§1–4](overlap_schedule_breaking_dec26.md)
  **0992360b2935d173f30409d694a615f25f76e188**.
* [Columns §§1–3](overlap_schedule_columns_dec26.md)
  **0af3494e8e99bbc22130965f8848da43fbe0af50**.
* [Supercurrent (4)–(8), (14)–(15)](overlap_supercurrent_separated_dec25.md)
  **c7243f773b7215c5e43a3654569860108ad099b8**.
* [Parts §§1–3](overlap_schedule_regulator_parts_dec27.md)
  **c842152274a6436ce4f478aa7aa5ff5cf396eec9**.
* [Trace (1)–(2)](overlap_regulator_trace_dec27.md)
  **ddbd7eeca8e73e6c5bfd441a3d6dbb4200ff4f2b**.


## 1. Transport estimate

Use the increasing schedule of Common §1 with
the choices of Regular, Stretch and One step.
Make these choices before forming the columns,
selecting limits and applying the physical
comparisons of Parts and Trace. Retain their
almost-every-coupling and period selections.
The bare couplings are exactly those of
Common (1). This is an admissible choice
of one common expansion throughout.

At step $s+1\to s$ put $L_{s+1}=L(J_{s+1})$
and $M_{i,t}=a_i/a_t$ for $i\le t$.
Write $x_s=x+(11/(3\pi^2))\log M_{0,s}$
for the reference inverse coupling,
$S_s=\exp((\log\log x_s)^2)$,
$t_s=S_s/\sqrt{x_s}$ and $h_s$ for the
slot weight. Use $\mathcal M_s$ of Breaking
(4), on the two profile and three field
coordinates of the charge $-1$ spinor
channel. Write $\rho_N$ for the norm of
$\mathcal M_0\cdots\mathcal M_{N-1}$ as
in Parts, and $a_N\Lambda_N$ for the
size at level zero of the current with
coefficients $\hat u$ of Breaking (8).

**Theorem.** For every $0\le i\le t\le N$
and vector $c$ in these five coordinates,
$$
 \boxed{
 e^{-C S_t^{1/2}} |c|
 \le
 \frac{M_{i,t}^{1/2} h_t t_t}{h_i t_i}
        |\mathcal M_i\cdots\mathcal M_{t-1}c|
 \le e^{C S_t^{1/2}} |c| .
 }                                                                 \tag{1}
$$
The constant is independent of cutoff and
period. In particular with $\beta_N$ the
actual bare-end inverse coupling before the
collar shift, for every sufficiently large
selected period $d$ and $N\ge N_0(d)$,
$$
 \boxed{\qquad
      c_d\beta_N \le \frac{\rho_N}{a_N\Lambda_N}
                 \le C\exp(C S_N^{1/2}) .
       \qquad}                                                     \tag{2}
$$
Here $c_d>0$. The upper bound uses only
the transport and the nonzero size of the
bare vector. The lower bound uses the
physical anomaly. The result holds also
in the reflected channel.

## 2. One interval

Divide each $\mathcal M_s$ by the scalar
$L_{s+1}^{-1/2}(h_s t_s)/(h_{s+1}t_{s+1})$
of Breaking (4) and write the result as
$\widetilde{\mathcal M}_s$. Its ordered
product on $[i,t]$ will be denoted by
$P_{i,t}$, including $P_{i,i}=1$. This is
only a factorization of the product in (1).
Use a fixed induced norm throughout.
Call an interval eligible here if
$$
 \begin{gathered}
    t<N,\quad J_s=j,\quad h_s=h\quad(i\le s\le t),\quad
              x_t\le 2x_i,\qquad
   \sum_{\substack{i\le s<t\\\mathrm{steps}}}
               \frac{S_s^{1/4}}{x_s}\le\frac1{64}.
 \end{gathered}                                                    \tag{3}
$$
All its subintervals obey (3).

Fix an eligible interval, put $L=L(j)$,
and take the actual columns $\mathcal D_s$
of Breaking (4) built from the full history
above it. Use as comparison at each $s$
the array $H_s$ of One step for this top
$t$ and vector $c$, multiplied by $t_t/t_s$.
It has reading $c$. Use the actual transfer
on the interval with the child sum multiplied
by $L^{1/2}t_{s+1}/t_s$ at step $s+1\to s$.
It maps the column of $c$ to the column
of $\widetilde{\mathcal M}_s c$. Its error
on the comparison is at most
$S_s^{1/8}|c|/x_s$ by One step (1), since
$t_t/t_s\le1$.

At level $s$ split the difference between
the transported actual column and the
comparison by its reading $\delta_s$,
$$
 \mathcal D_s[P_{s,t}c]-(t_t/t_s)H_s
               =\mathcal D_s[\delta_s]+R_s,\qquad
       \delta_s=P_{s,t}c-c ,
$$
where the five readings of $R_s$ vanish.
Here $R_s$ is an array, distinct from the
derivative order of Step. At the top,
$\delta_t=0$ and $\|R_t\|\le C_j|c|$ by
Breaking (4) and the compact initial choice
of Stretch §3. The pre-ratio bound here
matters. At subsequent levels read the sum
of the transfer of $R_{s+1}$ and the local
comparison error and call that reading $z_s'$
to distinguish it from the wave variable.
Subtract its actual column to obtain $R_s$.
By linearity,
$$
 \begin{split}
 \delta_s&=\widetilde{\mathcal M}_s\delta_{s+1}+z_s',\\
 |z_s'|+\|R_s\|
    &\le (C_j/L)\|R_{s+1}\|+(S_s^{1/4}/x_s)|c| .
 \end{split}                                                       \tag{4}
$$
Indeed Breaking (5) gives $C_j L^{-3/2}$
on the zero-reading part before multiplying
by $L^{1/2}t_{s+1}/t_s$. Reading and column
subtraction cost pre-ratio constants by
Columns (2) and Breaking (4). A finite
constant on $S_s^{1/8}/x_s$ is absorbed by
Regular (2). The same expansion is used
on both sides of each subtraction. In
particular no intermediate column is
identified with its compact representative.

Write $\lambda=C_j/L$ for the coefficient
in (4) and $\|R_t\|\le C_j^{\,*}|c|$ at
the top. Summing (4) and retaining the
positive terms on the left gives
$$
 \begin{aligned}
 \sum_{\substack{i\le s<t\\\mathrm{steps}}}|z_s'|
   +(1-\lambda)
       \sum_{\substack{i\le s<t\\\mathrm{steps}}}\|R_s\|
 &\le\left(\lambda C_j^{\,*}+
             \sum_{\substack{i\le s<t\\\mathrm{steps}}}
                    S_s^{1/4}/x_s\right)|c|
 \le \tfrac18|c| .
 \end{aligned}                                                     \tag{5}
$$
Take $\lambda<1/4$ and
$\lambda C_j^{\,*}\le1/64$ in the finite
pre-ratio choices of Breaking (1).

For the fixed interval let $B$ be the largest
norm of $P_{l,r}$ on **all** its subintervals,
including empty products. Reapply the comparison
starting at each $r$, retaining the very same
$\mathcal M_s$. Equations (4)–(5) give
$$
   (P_{l,r}-1)c=
        \sum_{\substack{l\le s<r\\\mathrm{steps}}}P_{l,s}z_s',
   \qquad B\le1+B/8 .
$$
Each $z_s'$ here is for the interval with
top $r$. Thus $B\le8/7$,
$\|P_{l,r}-1\|\le1/7$ and
$\|P_{l,r}^{-1}\|\le7/6$. This avoids
applying a constant larger than one per
step to the leading readings.

## 3. All intervals and the physical scale

For a single unrestricted step (4) of
Breaking bounds the distance of
$\widetilde{\mathcal M}_s$ from the identity
by $2C_j/L_{s+1}$. Thus its norm and inverse
norm are at most two after ratio choice.
Use this estimate on the bare step, steps
changing $J_s$ and steps changing $h_s$.

The number of changes of $J_s$ through
$t$ is bounded by $C(1+\log\log x_t)$
by the cubing condition in Common §1.
Use successive doublings and at most one
remaining factor in $(1,2)$ on each weight
ramp of Step (1). The total number of
doublings through $t$ is at most
$\log(h_t/h_0)/\log 2$. The remaining
factors are at most one per visited plateau.
The endpoint weights are among the finite
choices of Step (3), so these counts are
bounded by $C(1+\log x_t)$. This also
counts a truncated ramp. No stationary
comparison passes through a change of
index or a changing weight.

For the other steps within $[i,t]$ separate
as single steps those crossing a dyadic
boundary of $x_s$ (use half-open dyadic
intervals). There are at most
$C(1+\log x_t)$ of them. In each remaining
string form consecutive intervals greedily
with the sum in (3) at most $1/64$. Each
summand is at most $1/128$ by delay. Each
interval except the last in a string
therefore has sum at least $1/128$. The
reference increments satisfy
$x_{s+1}-x_s\ge (11/(3\pi^2))\log 3$
and $x_{s+1}/x_s\le2$. Hence
$$
 \begin{split}
 \sum_{\substack{i\le s<t\\\mathrm{steps}}} S_s^{1/4}/x_s
 &\le S_t^{1/4}\,
   \frac{6\pi^2}{11\log 3}
           \sum_{\substack{i\le s<t\\\mathrm{steps}}}
                         \log(x_{s+1}/x_s)\\
 &=\frac{6\pi^2}{11\log 3}\,S_t^{1/4}\log(x_t/x_i) .
 \end{split}
$$
The first inequality uses $u-1\le2\log u$
for $1\le u\le2$. The total number of
factors, counting each eligible interval
once, is bounded by
$C(1+\log x_t)S_t^{1/4}\le C S_t^{1/2}$.
For the last inequality put $u=\log\log x_t$
and use $u\le u^2/4$ for $u\ge4$.
Multiplying the norm and inverse norm
bounds in their respective orders proves
(1).

On $(v;0)$ the five-dimensional product acts
as the physical two-current transport with
the derivative profile, by Parts §§2–3.
Indeed the current profile is $a_N\partial f$,
so a constant $f$ gives zero identically
and an affine $f$ gives the current with
the factor $a_N/a_0$ between the two
profile tests. The physical size of the
image of $(\hat u;0)$ is $a_N\Lambda_N$
up to the fixed coordinate conversion
of Parts (d). The bare vector satisfies
$|\hat u|\ge1/4$ by Breaking (8)–(9).
Divide the upper estimate of (1) on the
unit ball by its lower estimate on this
vector. The scalar in (1) cancels. This
proves the upper bound of (2).
For the lower bound apply Parts (d) to
the trace component and Trace (2),
$$
 \frac{\rho_N}{a_N\Lambda_N}
   \ge \frac{c_d}{|\hat u_2|}
   =\frac{c_d}{k_1}\left|\frac{k_1}{\hat u_2}\right|
   \ge c'_d\,\beta_N ,
$$
where $0<k_1\le1$. The lower bound excludes
a cutoff-independent ratio. The upper
bound pays for a factor $e^{-2S_N}$ but
does not by itself pay for $1/\beta_N$.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
