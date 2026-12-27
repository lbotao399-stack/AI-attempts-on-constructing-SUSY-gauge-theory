# Returning a family of small-scale fields to one physical test

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D06.2, D08, D09, E12.2, E14.2, F05 and F06.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **8fe34ccf818e7750409273e3bd343a27caa83c1f**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use the profile and support prescriptions of
Proposition 118.6 and Lemma 118.7 on pp. 954–955 through
the adjoint columns. Assume the estimates below.

* [Flux (1)](overlap_full_action_flux_dec26.md)
  **9316e4b64ba9e0dbcae94c8efed73b8657c4bad3**.
* [Short (1)–(4) and (8)](overlap_schedule_short_distance_dec26.md)
  **405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2**.
* [Columns (1)–(8)](overlap_schedule_columns_dec26.md)
  **0af3494e8e99bbc22130965f8848da43fbe0af50**.
* [Step (1)–(4)](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Common (1)–(4)](overlap_schedule_common_dec26.md)
  **c07cdcd69795530093b3566ba10ce8640ca61923**.
* [Products (1)–(4)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Fields (2), (16)](overlap_fields_all_dimensions_dec25.md)
  **62a24320746e84e9a011578754baed6f9886bbbd**.
* [Limits §§1, 4 and (8)](overlap_schedule_limits_dec26.md)
  **6cb1cb6755310124994ad9b99596bf95b2c66336**.
* [Translations (1)](overlap_schedule_translations_dec26.md)
  **5f988c639db34254db83b538ce41e709b3d2a66e**.

## 1. Which part of the matrix is needed

Use the separated centered fields of Flux on the
common massless SU(2) adjoint Majorana overlap
sequence, with periodic links, four antiperiodic
spin directions, trivial center background, all
saturated coefficients and one original vacuum.
Let $q$ run over interior levels of Short,
$a_q$ their spacing, $M_{i,q}=a_i/a_q$.
Use $M=M_{0,q}$ and $P_q$ of Short (1).
For a fixed top $w$ of one parity the single-field
coordinates of Short §1 are $(d,\gamma)$ with
$d$ the dimension of a field, $\gamma$ a profile
multi-index, $d+|\gamma|\le w$. Use the physical
reference $r$ of Short (4) for that space.
The period limit has already been taken. Use the same coordinates in all estimates
at $q$, in the $a_q$ units of Short.

For a total dimension $b\le w$ in this parity let
$\Pi_{\ge b}$ keep just the coordinates with
$d+|\gamma|\ge b$. For every $\delta>0$,
$$
 \boxed{\displaystyle
  \|\mathcal L_{q,r}\|\le C_\delta M^{w-4+\delta},
   \qquad
  \|\Pi_{\ge b}\mathcal L_{q,r}^{-1}\|
                      \le C_\delta M^{4-b+\delta}.}                \tag{1}
$$
The first estimate is Columns (8). For the second,
in the $\rho_s$ units of Columns use the exact order
$$
   \mathcal L_{q,r}^{-1}
          =M_{r,q}^4\mathcal M_r\cdots\mathcal M_{q-1}.
$$
An input $(d,\gamma)$ in Columns (6) contributes
to $(d',\alpha)$ only when
$\gamma\le\alpha$ and $d'+|\alpha-\gamma|\le d$.
Thus the total dimension cannot increase, and the
projection at the left can be inserted between
every two factors and at the right. By Columns
(1), (5)–(6) the column factor in a projected step
of ratio $L=L_{s+1}$ has bound
$$
   L^{-d}(\rho_{s+1}/\rho_s)^{|\gamma|}
                  \le 4^{|\gamma|} L^{-b}.
$$
The remaining matrix on this fixed list has bounded
norm depending only on $w$. Indeed $t_s/t_{s+1}$
is bounded, $h_s/h_{s+1}\le1$ for the slot weights
of Step, the off-diagonal entries in Columns (5)
have bound $L^{-9/10}$ after the column factor,
and there are a fixed number of indices and
multinomial coefficients. For a fixed constant
$C_w\ge1$ and any $\delta'>0$ we have
$$
                 C_w^{q-r}\le C_{w,\delta'} M_{r,q}^{\delta'}
$$
since $L(J_s)$ tends to infinity on the common
schedule. The fixed references cost constants.
Converting the two ends to the units of Short
costs at most $C b_q^{2w}$ with
$b_q=\lceil(\log x_q)^2\rceil$ for the running
parameter $x_q$. Use smaller $\delta'$ for each
loss. This proves (1) at the cutoff and on taking
the selected limits at each fixed $q$. In
particular a coefficient returning to *high*
total dimension gains its own power in (1)
even in the presence of all lower dimensions.

## 2. Averaging over centers

Let $\psi$ be any fixed smooth compactly
supported shape, $\psi_z(x)=\psi((x-z)/a_q)$.
Allow a fixed linear operation on physical
directions taking every eligible top $b\le w$ of
the input to top at most $b+\sigma$ of the output,
where $\sigma$ is $0$ or $1/2$ here. It acts on
the coefficient vector while retaining the given
test. Include the identity for $\sigma=0$.
If the input has top at most $w-1$ and
only the operation through $w-1$ is known,
extend it by zero on a fixed complementary
space at top $w$. This auxiliary extension
will never act on a higher input.
It suffices to have such a map on the quotients
in Flux (1). In fact in finite dimension choose a
basis of the quotient compatible with its increasing
subspaces. Lift its images at their respective
output tops. If different references are used,
change to one fixed eligible reference before
doing this, with the exact maps of Short (4).
They and their inverses preserve the filtration
by Columns (6)–(7).

Suppose $Z_{q,z}$ is a centered field
$\overline O^{[q]}(V_q;\psi_z)$ with $|V_q|\le P_q^C$
of top $w$. Let $Z'_{q,z}$ be the result of
applying the stated operation in physical units.
For a scalar $c_q$ independent of the center and tests,
assume
$$
                   |c_q|\le C P_q^C M^{w-4+2\epsilon},
                      \qquad\epsilon=1/100 .                        \tag{2}
$$
Then there are physical directions $v_q$ at top
$w+\sigma$, independent of $g,W$, for which
$$
 \boxed{\begin{aligned}
 \bigg|a_q^{-4}\int g(z)\,\omega(c_q Z'_{q,z}W)\,d^4z
          -\omega(\overline O(v_q;g)W)\bigg|
       &\le C_{g,W} P_q^C M^{-1+3\epsilon}.
 \end{aligned}}                                                    \tag{3}
$$
Here $g$ is smooth compactly supported and $W$ a
fixed exterior word separated from its support.
In particular both expressions are tested on
separated sets for all sufficiently large $q$.
The directions can depend on the shape and the
input coefficients. The estimate adds over any
fixed finite number of terms of this kind.

## 3. Proof with the profile derivatives retained

At fixed $q$ use the exact inverse in Short (4)
with $a_r^{-4}$ at the physical reference. The
component at total dimension $b$ is bounded by
$C P_q^C M^{4-b+\epsilon}$ by (1). Hence after
multiplication by $c_q$ it costs
$$
                 C P_q^C M^{w-b+3\epsilon}.                         \tag{4}
$$
Apply the physical operation to this component.
It gives a fixed number of coordinates of total
dimension at most $b+\sigma$, with the same
bound since the operation is fixed. In particular,
if that coordinate has profile derivative $\gamma$,
this derivative now acts in fixed physical units.
We do not estimate it by $a_q^{-|\gamma|}$
at a point.

For $y$ the profile argument, the integrated
profile is
$$
 \begin{aligned}
    a_q^{-4}\int g(z)\psi((y-z)/a_q)\,d^4z
                   &=\int \psi(u)g(y-a_q u)\,d^4u\\
                   &=\sum_{\substack{|\beta|\le w-b\\
                                         \mathrm{Taylor\ multiindices}}}
                     \frac{(-a_q)^{|\beta|}}{\beta!}
                        \left(\int u^\beta\psi(u)\,d^4u\right)
                        \partial^\beta g(y)
                        +\mathcal R_q(y).
 \end{aligned}                                                     \tag{5}
$$
Here $w-b$ is a nonnegative integer. For any
integer $l\ge0$, the integral Taylor formula
applied also to all derivatives through $l$ gives
$$
      \|\mathcal R_q\|_{C^l}
         \le C_{\psi,w,l}\,a_q^{w-b+1}
                        \|g\|_{C^{l+w-b+1}} .
$$
The supports stay in a compact neighborhood of
the support of $g$ disjoint from $W$. All the
original $\gamma$ derivatives pass through the
integral on the first line of (5). Its equality
also holds as an integral of tests for the
field, by continuity on that compact set.
Choose $l$ large enough to pay for them and
the four-space seminorm of Limits §§1, 4, (8),
including the larger list of Short §1. Combining (4) and
(5) gives a cost at most
$$
 C_{g,W}P_q^C M^{w-b+3\epsilon} a_q^{w-b+1}
             \le C'_{g,W}P_q^C M^{-1+3\epsilon}.
$$
Every Taylor term has total dimension at most
$b+\sigma+w-b=w+\sigma$. Include these terms
in $v_q$. At a common output reference $r$ in
Columns units the change from derivative slot
$\gamma$ to $\gamma+\beta$ requires the factor
$\rho_r^{-|\beta|}$ since the test in each
slot carries its own power of $\rho_r$. This proves
(3). It makes no boundedness assertion about
the individual returned coefficients.

If the input was restricted to top $w-1$,
the inverse in (1) maps it into that same
subspace. Formula (4) still holds with the
displayed larger $w$ in the exponent, so
the last Taylor order is **one greater**
than it would be with $w-1$ throughout.
This extra order is needed when a lower
single-field subtraction carries the original
high normalization.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
