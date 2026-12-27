# Accumulation of the errors in the two lowest matrix products

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E13.2, with E07.2 and E12.2 inputs.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **3cd1e70857059c08f0d5b1acd38c6cfa0446986a**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use (13.6)–(13.9), (14.1)–(14.5) and (126.4)–(126.17)
through Parity and Columns on the real massless adjoint fit.
We keep the bare end, all signs, the prescribed reference
vectors and the common physical units of Products.

* [Parity (1)–(5)](overlap_coincident_marks_parity_dec26.md)
  **031cd21201bac627da50c66b3fc2b1c3a1cf8966**.
* [Common §1](overlap_schedule_common_dec26.md)
  **c07cdcd69795530093b3566ba10ce8640ca61923**.
* [Step (1)–(5)](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Columns (1)–(8)](overlap_schedule_columns_dec26.md)
  **0af3494e8e99bbc22130965f8848da43fbe0af50**.
* [Tests §§1–2](overlap_division_tests_dec24.md)
  **91e6fc7d795a6984db065e1c4855a78dffcd575b**.
* [Connected §§1–2](overlap_division_connected_dec24.md)
  **410a60374454c009fc491f795d845805283f7f17**.
* [Products (1)–(9)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Insertions §2](overlap_division_insertions_dec24.md)
  **580320f6fd4bbbce6466c0472710532b7ed59b82**.
* [Line §§1–4](overlap_physical_current_line_dec26.md)
  **033ce6d20691f5d7dcf0cb69eda3142b63755f15**.
* [Comparison §§1–4](overlap_current_comparison_contacts_dec26.md)
  **4672fd94a4703353106bbe6690ebfc8e80f1a6c3**.
* [Graph §4](overlap_microscopic_marks_graph_dec26.md)
  **634e9b24acb79b9589793c1cc9b97306c9a27d8e**.

## 1. Estimates

Write $M_{i,s}=a_i/a_s$ and $m_s=M_{0,s}$ for the
ratios on the common schedule,
$y=x_N=x+(11/(3\pi^2))\log m_N$ and $M=m_N$.
For the numerical block $M_s^{(w;w,0)}$ in Columns (4)
at $w=3$ or $7/2$ put
$$
               N_s=L_{s+1}^w M_s^{(w;w,0)} .
$$
It is a matrix of size six or 24. For $H_w$ of
Parity §1 at that step we prove
$$
      \boxed{\displaystyle
           \|N_s-H_w\|\le C_\delta x_s^{-1+\delta}
                              \qquad(\delta>0).}                    \tag{1}
$$
Here and below scalar multipliers of the identity are
written as scalars. In particular with $\mathcal L_{s,i}$
of Columns (7) restricted to the indicated lowest
weight and constant reading, uniformly over all eligible
intervals $i\le s\le N$ and for every $\delta>0$,
$$
 \boxed{\displaystyle
   \left\|M_{i,s}^{4-w}\mathcal L_{s,i}\right\|
       +\left\|\big(M_{i,s}^{4-w}\mathcal L_{s,i}\big)^{-1}\right\|
                              \le C_\delta\exp(C_\delta x_s^\delta).} \tag{2}
$$
The weight-three assertion also holds for the lift
of the current pair, whose profile derivative order is
zero. Throughout use the hypotheses of Parity and
Products, including the common pre-ratio and delay
choices, with the actual four-axis antiperiodic
massless adjoint overlap in trivial center background.

For two normalized microscopic currents of Graph (4)
on bounded physical profiles, the **numerical weights
at each starting site**, in front of the unscaled
clover times a centered letter and of the centered
local bilinear, respectively, satisfy
$$
 \boxed{\begin{aligned}
 \text{one current}&\quad C_\delta M^{-1/2}\exp(C_\delta y^\delta),\\
 \text{two-label bilinear}&\quad C_\delta M^{-1}\exp(C_\delta y^\delta)
                \qquad\text{as upper bounds on absolute values.}
 \end{aligned}}                                                     \tag{3}
$$
There is no additional bound on the deterministic
two-label scalar in (3). The exponential here has
argument a small power of $y$, not a small power
of $M$. The distinction will matter when only a
power of $y$ in the number of averaging segments
is available.

## 2. An approximation with a vanishing reading on the remainder

In this section work successively from $N$ down,
only through sufficiently large $x_s$. Use the
constant numerical column of Columns (4), denoted by
$D_s$ with the weight fixed. It has
$$
     P_wD_s=1,\qquad
     N_s=P_w\mathcal A_s D_{s+1},\qquad
     D_s=(\mathcal A_sD_{s+1})N_s^{-1}.                             \tag{4}
$$
Indeed there is no lower column or positive profile
order in this parity at the lowest weight. In a
one-label linear image the original profile site
lies below the anchor, by the parent rule of Connected
§1. This remains true after a merger with unmarked
terms since there is only one incident marked input.
Thus the local constant on the descendants of the
parent restricts to that at every child with the
lifted sign. Even on a long numerical record we need
only these descendants of the single anchor. They
lie in a box of diameter $C a_s$ by Tests §1. The
constant can be extended with the prescribed signs
away from the box at bounded test cost once $s$ is
large, since $\rho_s=b_s^2a_s$ tends to zero. This
proves (4) without identifying the signed profiles
on two sheets. By Columns (5), $\|D_s\|\le K(J_s)$
in the numerical norm up to a fixed bound and
$\|N_s^{-1}\|\le8$ since $1/2\le h_s/h_{s+1}\le1$
and $1\le t_s/t_{s+1}\le2$.

Use $C_j$ only for pre-ratio bounds as in Parity
and $p_s$ for finite products of scale polynomials
at the indicated step and its neighbors. All $C_j$
and $K(J_s)$ in local errors can be included in
$p_s$. For any numerical array $V$ approximating
$D_s$ one can correct its reading in $\mathscr L_s$
by adding the right inverse of Parity §2 applied to
$P_w(D_s-V)$. This multiplies the error by at most
a pre-ratio constant. In taking a new error from
an old **zero-reading** error one therefore has
by Parity (1) and (4) a factor at most
$$
                          C_j/L_{s+1}\le1/8 .                       \tag{5}
$$
The constant includes the reading adjustment and
the inverse bound. Impose this fixed requirement
with the others of Columns for both neighboring
orders. No $p_s$ occurs in (5).

First approximate $D_s$ by a member of $\mathscr L_s$
with the same reading, with error $d_s$. At the
first step use Parity (2) on the raw column, keeping
$G_0N_s^{-1}$ and making the indicated adjustment.
One can write $d_N=0$ for this first input.
Thereafter apply the same procedure to the approximant,
using (5) on the remainder. Provided $d_{s+1}\le1$,
the approximant has norm at most $K(J_{s+1})$ times
a fixed factor plus one. Thus
$$
       d_s\le d_{s+1}/8+p_s x_s^{-1/2},\qquad
       d_s\le C_\theta x_s^{-1/2+\theta}
                              \quad(0<\theta<1/2).                 \tag{6}
$$
The first inequality preserves $d_s\le1$ for large
$x_s$. The second is the geometric sum using
$x_l\ge x_s$ for $l\ge s$ and Step (4) separately
on each additive term.

We now construct a more accurate decomposition, writing
$$
 D_s=F_s+Y_s+B'_s+E'_s,\quad
      F_s\in\mathscr L_s,\quad Y_s\in\mathscr O_s,\quad
      P_w E'_s=0 .
$$
Here $B'_s$ is exactly the union term $B_s$ of Parity
(2) from $F_{s+1}$, right multiplied by $N_s^{-1}$.
Use the raw version of that rule at $s=N-1$.
At the first step take $F_s,Y_s$ from $G_0,G_1$
in Parity (2), right multiplied by the same inverse,
and make the zero-reading correction to $F_s$. This
gives $\|E'_{N-1}\|\le p_{N-1} x_{N-1}^{-1}$.

The following bounds close the induction. Suppose
$\|E'_l\|,\|B'_l\|\le1$ at already constructed levels.
Parity (4) yields $\|F_l\|+\|Y_l\|\le p_l$ by
the uniform bound on $D_l$. In particular at each
new step, including the first,
$$
 \begin{aligned}
 \|B'_s\|&\le p_s x_s^{-1/2},\\
 \|P_w B'_s\|
     +\operatorname{dist}(\mathcal A_{s-1}B'_s,\mathscr O_{s-1})
             &\le p_s x_s^{-1}.
 \end{aligned}                                                      \tag{7}
$$
As in Parity omit the last distance if the next step
is outside the range. These estimates use at most
two adjacent steps. For a sharper bound on $Y_l$,
subtract the approximant of (6) from $F_l+Y_l$
and apply Parity (4) to that difference. This gives
$$
       \|Y_l\|\le p_l(d_l+\|B'_l\|+\|E'_l\|)
           \le C_\theta x_l^{-1/2+\theta}+p_l\|E'_l\|              \tag{8}
$$
using a smaller exponent in (6). Thus we never
iterate a scale polynomial as the multiplier of
a first-order error.

At the step to $s$ use Parity (2) on $F_{s+1}$
and Parity (3) on $Y_{s+1}$. Put the resulting
odd polynomials, together with the approximation
to $\mathcal A_s B'_{s+1}$ in (7), into the new
$Y_s$ after right multiplication. The leading
part goes into $F_s$, and $B'_s$ is specified
above. Retain the other errors, including the
image of $E'_{s+1}$, as the remainder. After
adjusting $F_s$ to give this remainder zero
reading, we have
$$
 \begin{aligned}
 \|E'_s\|&\le\tfrac18\|E'_{s+1}\|
           +p_s x_s^{-1}+p_s x_s^{-1/2}\|Y_{s+1}\|\\
         &\le(\tfrac18+p'_s x_s^{-1/2})\|E'_{s+1}\|
                        +C_\theta x_s^{-1+\theta}.
 \end{aligned}
$$
The term with $1/8$ uses precisely (5). Distances in
(7) and Parity (3) can use the explicit polynomial
representatives there. The local constants in the
second line are controlled by taking $\theta/2$ in
(8). The coefficient of the old remainder is at most
$1/4$ for large $x_s$. Together with (7) this proves
the provisional bounds by descending induction,
first at one fixed $\theta$ and then with every
$0<\theta<1/2$ in the resulting geometric sum.
We obtain
$$
          \|E'_s\|\le C_\theta x_s^{-1+\theta},\qquad
          \|Y_s\|\le C_\theta x_s^{-1/2+\theta}.                    \tag{9}
$$

In (4) the leading part $F_{s+1}$ gives
$H_w P_w F_{s+1}+O(p_s x_s^{-1})$ by Parity (2).
Its reading differs from the prescribed identity
by $-P_w B'_{s+1}$, bounded by (7). The output
reading from $Y_{s+1}$ costs at most
$p_s x_s^{-1/2}\|Y_{s+1}\|$, by Parity (3) and
$P_w\mathscr O_s=0$. The union term gives the
second bound in (7) with the reading applied.
Use (1) of Parity and (9) on the remaining error.
At the bare first step Parity (2) itself gives
the bound. This proves (1) after choosing smaller
local losses. Any finitely many earlier levels
use Columns (5), uniformly over the incoming
histories. There is no summation of a fixed
$1/L_{s+1}$ error in this argument.

## 3. Both product estimates

At the lowest weight there is only the component with
$\gamma=0$ in Columns (6). For the product of two
currents we have $w_I=4+2(7/2-4)=3$ in Products (2),
so here too only $\gamma=0$ occurs. Thus by Columns (7)
$$
     M_{i,s}^{4-w}\mathcal L_{s,i}
             =N_{s-1}^{-1}\cdots N_i^{-1}.
$$
For the step $l$ denote the scalar $H_w$ there by
$H_{w,l}$. By (1), for $0<\theta<1$ and all sufficiently
large $x_l$,
$$
  \begin{aligned}
  \|H_{w,l}^{-1}N_l-1\|&\le C_\theta x_l^{-1+\theta}
                                     \le 1/2,\\
  \max\{\|H_{w,l}^{-1}N_l\|,\|N_l^{-1}H_{w,l}\|\}
                  &\le \exp(2C_\theta x_l^{-1+\theta}).
  \end{aligned}
$$
The finitely many earlier factors are bounded in both
directions by Columns (5). The step sizes in $x_l$ are
at least $(11/(3\pi^2))\log 3$. By the integral bound
for decreasing powers,
$$
   \sum_{\substack{i\le l<s\\\mathrm{levels}}} x_l^{-1+\theta}
       \le x_i^{-1+\theta}+
             \frac{3\pi^2(x_s^\theta-x_i^\theta)}{11\theta\log 3}.
$$
The ordered products need no commutation of the errors.
The scalar products telescope to
$$
   \prod_{\substack{i\le l<s\\\mathrm{levels}}} H_{w,l}
            =
       \begin{cases}
        (h_i/h_s)^2,&w=3,\\
        (t_i/t_s)(h_i/h_s),&w=7/2.
       \end{cases}
$$
Since $t_l=x_l^{-1/2}\exp((\log\log x_l)^2)$ and the
slot weights satisfy Step (1), (3), these numbers and
their inverses have polynomial bounds in $x_s$.
Taking $\theta<\min(1,\delta)$ proves (2).

## 4. The actual single and double starting coefficients

Use first the prescribed components of Products (1).
The vector at each reference and the factor $a_r^4$
of Products (3) are fixed. For a singleton of weight
$w$ the estimate at $s\ge r_w$ on both its coefficient
and its lifted array is therefore
$$
               C_\delta m_s^{w-4}\exp(C_\delta x_s^\delta).
                                                                    \tag{10}
$$
This uses (2) with a smaller exponent and the single
endpoint cost in Columns (5). In the two-current recursion
take $s\ge r_I$. The only forcing is from two singletons.
By (10) twice and Products (7), before or after the
one-step projection, it costs at most
$$
                    C_\delta m_s^{-1}\exp(C_\delta x_s^\delta)
$$
using Step (3)–(4) and $x_{s+1}\le 2x_s$. The profile
norm and all positions here are those of Products (4).
In particular the estimate holds on the local reading
of the product of the two profiles.

The linear input $Q_{s+1}$ in that formula has zero
readings. With the child sum and either of the output
maps to $Q_s,z_s$ the cost multiplier is
$C_j L^4 L^{-4}=C_j$ by Columns (3) at top three
and the pre-ratio projection bounds of Columns §4.
In the units $m_s^{-1}$ this gives $C_j/L\le1/4$,
already allowed in Products §3. From $Q_N=0$ the
geometric sum consequently gives
$$
        \sup_{r_I\le i\le N} m_i\big(\|Q_i\|+\|z_i\|\big)
                       \le C_\delta\exp(C_\delta y^\delta)
$$
where the undefined $z_N$ is omitted. For a fixed
ancestor sequence the second pass in Products (4)
then gives
$$
 \begin{aligned}
    m_s\|v_s\|
       &\le\sum_{\substack{r_I\le i<s\\\mathrm{ancestor\ levels}}}
           \|M_{i,s}\mathcal L_{s,i}\|\, m_i\|z_i\|\\
       &\le C_\delta\exp(C_\delta y^\delta).
 \end{aligned}
$$
Use (2) at three and $s\le 3\pi^2 y/(11\log 3)$,
absorbing this polynomial by a smaller exponent.

At $N$ a single raw current uses the weight
$1/(h_N t_N)$ and the bilinear $1/h_N^2$ in Insertions
§2. These and any fixed powers from converting the
coupling at the start are polynomially bounded in $y$.
There is no further sum over starting sites in an
individual weight. Formula (10) for both weights and
the last bound at $s=N$ prove (3). The comparison
of Comparison §4 and the current choice of Line
use bounded matrices on the two singletons and
allow also the corresponding finite changes by
singleton bilinears. Those changes obey (10) at
three. The remaining changes are scalar. This proves
(3) for the full prescription of Graph, without
estimating an uncompensated scalar by that formula.

These estimates concern magnitudes. They do not
identify an anomalous dimension or require a limit
of the scaled matrices.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
