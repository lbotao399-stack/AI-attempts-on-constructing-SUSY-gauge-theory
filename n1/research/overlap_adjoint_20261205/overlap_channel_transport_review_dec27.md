# Independent review of transport and the failed region

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, E07.2, 27 December 2026 UTC.

**Accept [Transport (1)–(2)](overlap_channel_transport_dec27.md)
and [Rough (1)–(5)](overlap_channel_rough_dec27.md)
under their cited analytic hypotheses.** I checked Transport at
**51fa1b8966c6d93d84b4ee856c437327f558644b**,
blob **02fd3ce9e20f27a6548e8d090100dced22ef2bc2**,
and both at **075320f27581846349f884c8fc275adf611ac48b**,
Rough blob **b6916fe451b79e9b3055ce184e9b7e9196dbba6a**.
All 10 and 14 cited local pins respectively match. The November
PDF has blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

Keep the selected massless SU(2) adjoint Majorana half-overlap,
periodic links, spin antiperiodic on all four axes, trivial
imposed center, zero angle, fixed smooth collar, orientation,
positive exponent, saturations and one denominator. The choices
precede the selected physical limits of
[Common §1](overlap_schedule_common_dec26.md) and
[Parts §§1–3](overlap_schedule_regulator_parts_dec27.md).

## Exact product and feedback

In [Breaking (4)](overlap_schedule_breaking_dec26.md) each of the
five readings has one curvature and one slot. Its common multiplier
is $L_{s+1}^{-1/2}h_s t_s/(h_{s+1}t_{s+1})$ with the slot weight
$h_s$ and weak radius $t_s$. Thus the multiplier removed on
$[i,t]$ is $M_{i,t}^{-1/2}h_i t_i/(h_t t_t)$, where
$M_{i,t}=a_i/a_t$. On Transport (3) the $h$ factors cancel.
For the comparison $H_s$ of
[Channel step (1)](overlap_channel_step_dec27.md) the reading
is $(t_s/t_t)c$. With $T_s$ the actual linear map, the error
of transferring the comparison of reading $c$ is exactly
$$
 L^{1/2}\frac{t_{s+1}}{t_s}
 \sum_{\substack{u\ \mathrm{over}\ o\\\mathrm{children}}}
     T_s\big((t_t/t_{s+1})H^u_{s+1}\big)
       -(t_t/t_s)H_s^o
 =\frac{t_t}{t_s}
 \left(L^{1/2}\sum_{\substack{u\ \mathrm{over}\ o\\\mathrm{children}}}
     T_s H^u_{s+1}-H_s^o\right).
$$
The outer ratio is at most one by
[Stretch (1)](overlap_channel_jets_dec27.md). At the top the
compact projected representative of Stretch §3 and the actual
column each cost a constant fixed before $L$. At all levels
the difference $R_s=\mathcal D_s[c]-(t_t/t_s)H_s$ has zero
reading. For the already transported input the additional term
is exactly $\mathcal D_s[\delta_s]$ with $\delta_s=P_{s,t}c-c$,
where $P$ denotes the normalized ordered product.

Transfer of this last term is the actual column on
$\widetilde{\mathcal M}_s\delta_{s+1}$. The reading $z'_s$
of the transferred $R_{s+1}$ plus the comparison error therefore
obeys $\delta_s=\widetilde{\mathcal M}_s\delta_{s+1}+z'_s$.
Reading and actual column subtraction are bounded by
[Columns §§2–3](overlap_schedule_columns_dec26.md) and Breaking.
The unread multiplier is $C_j L^{1/2-3/2}=C_j/L$ by Breaking (5).
[Regular (2)](overlap_channel_regular_dec27.md) absorbs the
finite constants on the error $S_s^{1/8}/x_s$ into
$S_s^{1/4}/x_s$ for the reference $x_s$ and
$S_s=\exp((\log\log x_s)^2)$.

For $\lambda=C_j/L<1/4$ and top cost $C_j^*$, summing gives
$$
 \sum_{\substack{i\le s<t\\\mathrm{steps}}}
 \big(|z'_s|+(1-\lambda)\|R_s\|\big)
 \le (\lambda C_j^*+1/64)|c|
 \le |c|/32\le |c|/8.
$$
Restart at every upper endpoint $r$ with **unchanged** actual
columns. For each lower endpoint $l$ the error is
$\sum_{\substack{l\le s<r\\\mathrm{steps}}}P_{l,s}z'_s$,
with the earlier factors on the left. Hence the maximum $B$
over these products satisfies $B\le1+B/8$, including empty
products. This gives $8/7$, distance $1/7$ from identity and
inverse norm at most $(1-1/7)^{-1}=7/6$.

## Schedule and physical current

The cubing condition in Common gives at most
$C(1+\log\log x_t)$ index changes. For the permitted ramp
choice of [Step (1)–(3)](overlap_schedule_step_dec26.md),
doublings cost in total at most $\log(h_t/h_0)/\log2$ and
there is at most one fractional rise per visited plateau,
including a partial ramp. This count uses the chosen ramps.
The ratio constraint alone would allow arbitrary smaller rises.
Each change, the bare step and each crossing of a half-open
dyadic interval are controlled by Breaking (4), since the
normalized distance is at most $2C_j/L_{s+1}$.

Within each remaining string every completed greedy interval
except the last has sum above $1/128$. From the lower increment
$11\log3/(3\pi^2)$ and $1\le x_{s+1}/x_s\le2$,
$$
  \sum_{\substack{i\le s<t\\\mathrm{steps}}}
     \frac{S_s^{1/4}}{x_s}
  \le \frac{6\pi^2}{11\log3}\,
             S_t^{1/4}\log(x_t/x_i).
$$
Thus even with arbitrary plateau lengths the total count is at
most $C(1+\log x_t)S_t^{1/4}\le C S_t^{1/2}$ by
$\log\log x_t\le(\log\log x_t)^2/4$ beyond the delay. Both
orders of multiplication in Transport (1) follow.

By [Supercurrent (4), (7)](overlap_supercurrent_separated_dec25.md)
the input $(v;0)$ vanishes on constant profiles. The affine
test gives $a_N/a_0$ times the constant current test. Thus
the invariant two-current restriction uses the fixed coordinate
conversion of Parts (11), (d). The image size of $(\hat u;0)$
is $a_N\Lambda_N$ in those coordinates. Breaking (8)–(9)
give $|\hat u|\ge1/4$ eventually. Dividing the upper bound on
the unit ball by the lower bound on this vector cancels the
common scalar. The full channel norm $\rho_N$ therefore obeys
Transport (2) from above. From below use the trace direction
of Parts (d) and [Trace (2)](overlap_regulator_trace_dec27.md),
$$
  \frac{\rho_N}{a_N\Lambda_N}
  \ge c_d |\hat u_2|^{-1}
  =\frac{c_d}{k_1}|k_1/\hat u_2|
  \ge c'_d\beta_N,
$$
since $0<k_1\le1$. This direction uses the selected anomaly
input at large fixed period and then sufficiently large cutoff.

## The same gauge equation on each list

[Matrix (4)](overlap_original_current_matrix_dec27.md) allows
one fixed choice. In Rough it is the equation divided by
$\rho_N$, with weight $9/2$, then multiplied back. At level
$l$ the column for its bounded effective vector costs at most
$$
 \frac{\|\mathcal M_l\cdots\mathcal M_{N-1}\|}{\rho_N}
 \le \|(\mathcal M_0\cdots\mathcal M_{l-1})^{-1}\|
 \le C_\epsilon M_{0,l}^{1/2+\epsilon}.
$$
The last step uses the product of the individual inverse
bounds with Breaking (1) as in Parts §2. The fixed excess
$1/1000$ of Breaking (6) alone would be insufficient for
arbitrary $\epsilon$. The unread part and the subtracted
lower readings use Breaking (10), (16) and
$\rho_N^{-1}\le C/(a_N\Lambda_N)$. This includes the raw
cost from Breaking, Lemma 1, with the whole differentiated
face under [Equations, Lemma 2(a)](overlap_schedule_field_equations_dec26.md).

Each forcing partition in
[Products (4)–(7)](overlap_schedule_products_dec26.md)
has one distinguished block. The exponents $w-4$ of the
blocks add to $w_J-4$ of Rough (2). Use the smaller losses
of Products §3 on proper sublists. If $w_0$ is the lowest
admitted field weight, the unread power of $L$ before
the reserve is
$4-\max(w_J+1,w_0)+w_J-4\le-1$.
This includes empty reading spaces. The upward recursion
costs at most the geometric sum $1/(3^{\epsilon/4}-1)$
in the units of that proof. An odd singleton has no number.
On even blocks with nonnegative weight, Taylor subtraction
in Products (8) leaves exponent
$4+(w_J-4)+1/20-(w_J+1)=-19/20$ before the window power.
Negative integral weights give at most $-19/20$ directly.
The sum with windows is bounded by $C_I/(1-3^{-9/10})$.

Keep corrected numbers on each complementary sublist as in
[Translations (5)](overlap_schedule_translations_dec26.md)
and Equations §4. The new singleton occurs once in the
exponent. The same incident coefficients therefore work with
every spectator. At fixed $s,d$,
[Limits (1), §4](overlap_schedule_limits_dec26.md) and
[Output §§2–3](overlap_variation_output_dec27.md) give the
bound before taking a bra, also for joint profiles. The
scalar remainders, pending local terms and exterior maps are
bounded there. Additional draws are probability kernels.
At the measured graph the coefficients and site counts cost
fixed powers of $1/a_N$, paid by arbitrary powers in
[Graph (2)](overlap_variation_graph_dec27.md) for the
prescribed windows and geometry. Each insertion uses the same
probability tensor factor. The equation uses the differentiated
face and the full deletion rule, including the two orders of
the cross term with their factor $1/2$. This proves the first
line of Rough (1). The second follows by the exact multiplier
$k_1\rho_N/(a_N\Lambda_N)$.

## The two charges and the rate

For charge minus, [Support §§1–2](overlap_regulator_support_dec27.md)
keeps every preceding negative decision in the first-failure
split. All incident terms carrying the distinguished label
retain that decision in the same first integration. For chains
the grouped block estimate precedes absolute summation.
At $j=J_N$ the corrected startup exponent is $c'_j S_N^2$.
For fixed $0<\epsilon<1$ its ratio to $S_N^{2-\epsilon}$
exceeds any fixed constant eventually by Step (3).
Writing $u=\log\log x_N$, the logarithms of all finite losses
are bounded by a polynomial in $1+u$ times $1+e^u$.
Dividing this bound by $\exp((2-\epsilon)u^2)$ gives zero
in the limit. Thus $e^{-4S_N^{2-\epsilon}}$ is available
after these costs.

Start at $N-1$ with the actual columns from $N$. Earlier
unread steps with the inverse have multiplier at most
$4C_j/L_{l+1}$. The final lift costs $4L_N^{1/2}$. The
denominator for the gauge coordinate tends to one. This
leaves $|e_N(G)|+|\kappa_N(G)|\le e^{-2S_N^{2-\epsilon}}$.
Support (2) and Rough (1) now pay respectively for the two
currents with the remainder and for the gauge component.

For charge plus, Support (4)–(5) applies to the whole kinetic
equation and the negative of the whole overlap contribution.
The neutral common root indicator includes both one-slot
terms. With the separated reflected test the differentiated
smooth mask has total charge $-1-1=-2$ modulo four and drops
out at each admitted field. The sharp limit uses bounded
weighted densities at fixed cutoff. The surviving distant
deletions and the **unmasked** lower bound on the reflected
pair give the estimate on the weight $7/2$ coordinate.
Hence the completed charge-plus term costs $C_{s,d,I}a_N^{1/20}$.
The same argument would require further justification for
distinct flags on individual hops.

Finally $a_N^{1/20}=a_0^{1/20}\exp(-3\pi^2(x_N-x)/220)$.
Since $S_N^{2-\epsilon}/x_N\to0$ and
$(C S_N^{1/2}+\log(1+2x_N))/S_N^{2-\epsilon}\to0$,
both terms of Rough (4) obey (3). The measured replacement
of Support §3, including the chain tail and differentiated
collar, has an arbitrary positive spacing power. This
comparison is first at fixed $s,d$.

The full gauge row has $e_N=1$ and zero current and remainder
in charge minus. Define its successful part by subtraction,
also for charge plus and all numbers. The change in
[Weights (9)](overlap_regulator_weights_dec27.md) is bounded
by $C_{s,d,I,\epsilon}(1+|e_N^i|)e^{-S_N^{2-\epsilon}}$.
Parts (2) bounds the unmasked coefficient. This proves
Rough (5), including the sign of the trace term. Reflection
exchanges the charges in the same checks.

## Independent finite checks and scope

Using exact rationals in Python and SymPy I tested an
eight-step noncommuting model with five readings, two unread
coordinates, $L=9$ and $t_s=(100-s)/100$. The actual and
comparison lifts had distinct unread parts. On all 45
subintervals including the empty ones, 120 internal step
checks gave the telescoping scalar, zero residual readings,
ordered feedback identity and the stated norm bounds.
I checked 87,381 strings of length zero through eight with
step costs $1,2,3,4$ in units of $1/512$, and 37,637
subintervals of doubling ramps from integers $1$ through $32$
to integers up to $129$. I also checked 22,621 choices of
the distinguished sublist for lists of length zero through
four with weights in $\{3,7/2,4,9/2,6,15/2\}$.

The estimates leave the successful gauge term at coincidences
and its curvature comparison open. No bound on a raw product
after deleting its prescribed subtractions follows here.

Signed by **OpenAI Codex GPT-6**, independent internal reviewer
**/root/curl_review** under Li Botao. Same-family AI review,
without cross-family, human referee, formal verification or scoring
authority.
