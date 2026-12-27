# Local subtractions for a shrinking cluster with all its prescribed contacts

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D08, D09, D12, F01, F05 and F06.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **29a709ab6e9cd10685fbbfb433c75c18d7d22df0**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Assume the November inputs including the profile and support
estimates of Proposition 118.6 and Lemma 118.7 on pp. 954–955,
and the cited adjoint estimates. The donor's (126.22) on
pp. 1038–1040 uses separation. Only the adjoint Products
prescription will be used at coincident arguments.

* [Inverse (1)–(3)](overlap_diagonal_density_inverse_dec26.md)
  **8e098c4377c726664d5d7be0770cb4d158a989b2**.
* [Generation §§1–6, (2)–(20)](overlap_schedule_generation_dec26.md)
  **702d2bc52d65bc6a58f90f4540b00a5fa5a1c3b1**.
* [Short §§1–3, (1)–(4), (8), Lemma 1](overlap_schedule_short_distance_dec26.md)
  **405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2**.
* [Products §§1–5, (1)–(10)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Limits §§1–5, (1)–(11)](overlap_schedule_limits_dec26.md)
  **6cb1cb6755310124994ad9b99596bf95b2c66336**.
* [Columns §§1–4, (1)–(8)](overlap_schedule_columns_dec26.md)
  **0af3494e8e99bbc22130965f8848da43fbe0af50**.
* [Step §§1–2, (1)–(5)](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Return (1)–(5)](overlap_full_action_return_dec26.md)
  **b6feb990635d49475411435d7399f062e56ea721**.
* [Reflection §§4–5, (10), (13)–(14)](overlap_schedule_reflection_dec26.md)
  **beb174559c379ad9e4ffc9b8e89671e49aeee1ba**.

## 1. The inputs at a single root

Keep the regulator, boundary conditions and limits of Inverse.
Fix $n\ge2$ polynomial fields, with their original columns and
test derivatives as in Short §1. Their tops $\Delta_i$ include
the derivative orders. Use the level-$q$ root $o$, spacing
$a_q$, ratio $M=M_{0,q}$ and factor $P_q$ of Inverse. A
profile $\varphi_{i,o}(x)=\varphi_i((x-o)/a_q)$ has rescaled
support in a fixed ball and bounded rescaled derivatives
through all fixed orders used below. The shapes can depend on
$o,q$. They may coincide.

In the original Products exponent **before** the scalar change
of Translations, replace the square-zero source $\eta_i$ by
$M^{4-\Delta_i}\eta_i$. Denote the resulting exponent by
$S$. It includes every local subtraction of Products (4)
and (8). For each nonempty subset $I$ of the ordered list
$\mathbf n=\{1,\ldots,n\}$ put
$$
 w_I=4+\sum_{\substack{i\in I\\\mathrm{labels}}}(\Delta_i-4),
 \quad b=\max(5,\lceil w_{\mathbf n}\rceil),
 \qquad
 \varpi_I=\begin{cases}b& I\text{ even},\\ b+1/2&I\text{ odd},\end{cases}
 \qquad \theta_I=\varpi_I+3/4 .
                                                                    \tag{1}
$$
Parity is that of the product of the indicated fields.
Fix one integral-one smooth shape $\psi_I$ for each $I$,
in mutually disjoint closed balls outside the original
ball with positive gaps, all in a larger fixed ball.
These are distances in rescaled coordinates.
For $d_I\in V_{\le\varpi_I}$ let $O(d_I,\psi_I)_o$
be the single field of Generation (3) with the Products
scalar. With $\eta_I$ in increasing order use
$$
           S-\sum_{\substack{\varnothing\ne I\subseteq\mathbf n\\
                              \mathrm{source\ subsets}}}
                            \eta_I O(d_I,\psi_I)_o .
                                                                    \tag{2}
$$
All coefficients in this calculation use the combined
source algebra of Products §2. In particular $d_I$ is
subtracted in the order of the **source coefficient**,
before the final conversion to physical order. Each such
field occurs with a single square-zero source of its
own parity. Moving odd variables into order is done
before collecting subsets. A repeated original variable
kills that term.

Let $D_s(I)$ be the evaluated nonscalar arrays on $\eta_I$
after integration down to level $s$. Use ordinary placement
above $q$, move to one root at $q$ as in Generation §3 and
retain the ancestor below. At $q$ use both the usual cost
per root before the move and the one-root cost after it.
Keep the two units of cover of Generation (4).

**Claim.** For all sufficiently large interior $q$ and
cutoffs beyond the required windows, there are $d_I$ such
that for every $\delta>0$ and some fixed finite $B\ge1$
$$
 \begin{aligned}
 |d_I|&\le C_\delta M^\delta,\\
 |D_s(I)|&\le C_\delta M^\delta
       \begin{cases}
           M_{q,s}^{B|I|}, &s\ge q,\\
           M_{s,q}^{-\theta_I}, &s\le q .
       \end{cases}
 \end{aligned}                                                      \tag{3}
$$
Only the onset and constants can depend on $\delta$.
The construction works with the same coefficients beside
all exterior words at a fixed positive distance. They
may depend on the cutoff, period and root. There is no
estimate in (3) for a scalar.

## 2. Levels at and above the cluster

In (2) first let all vectors already entered satisfy the
first bound in (3). Set any others to zero. For a fixed
$I$, expand by using a disjoint family of correcting
subsets and the still unused original labels in $I$.
Treat each correcting subset as one physical occurrence.
On each such list the augmented Products prescription
has precisely the indicated starting terms. Indeed a
multi-label subtraction involving a correcting field has
disjoint profiles and vanishes by Products §§4–5. Within
the original labels all subtraction terms are kept.
The maps at zero sources commute with the substitution
of the ordered $\eta_I$ in the independent sources,
by expansion in the finite even algebra. This proves the
assertion also for the arrays at every level. At each
fixed list length the number of such terms is bounded
independently of $q$.

For an original occurrence of dimension $w$ in column
$(w,\gamma)$ write $h=w+|\gamma|\le\Delta_i$. All
fixed reference factors are bounded. Its profile
derivative supplies $C M^{|\gamma|}$ and leaves the
shape $\partial^\gamma\varphi_i$ in rescaled coordinates.
For $s\ge q$ its remaining local test cost through the
required fixed order $k$ is at most
$$
 C\max(1,\rho_s/a_q)^k\le C P_q^C,\qquad
       \rho_s=b_s^2 a_s ,
$$
by Short Lemma 1(a), with $b_s$ the cover parameter there.
Thus its total factor multiplying a dimension-$w$
occurrence is bounded by $C P_q^C M^{4-w}$.
This also covers a linear combination of lower columns.

For a correcting occurrence of top $\varpi_J$ the vector
at $q$ is $E_q d_J$ of Generation (3), of norm at most
$P_q^C|d_J|$. By Short (4) and the projected bound
Return (1), each physical coordinate $(w,\gamma)$ of
total dimension $h$ has coefficient at most
$$
        C_\xi P_q^C M^{4-h+\xi}|d_J| \qquad(\xi>0).
$$
In this formula the inverse has input in $a_q$ units
and output in fixed reference units. Changing from
one common reference to the individual ones in Products
only lowers or preserves the total dimension by Columns
(6)–(7). These fixed changes and their inverses have
bounded norm. For the latter, each change between fixed
levels is a finite product of the bounded step matrices
or their inverses. A column with an external derivative
uses the same change on the lower field with that
derivative on its profile, by the product rule in
Columns (6). Equivalently the change of basis over
all $(w,\gamma)$ is triangular by total dimension
with invertible diagonal blocks. No total derivative
field is identified with another by a field equation.
After evaluating the test as above, this leaves at most
$C_\xi P_q^C M^{4-w+\xi}|d_J|$.

For the resulting list of actual dimensions $w_l$,
Products (6) therefore has the cancellation
$$
 \left(\prod_{\substack{l\\\mathrm{occurrences}}}M^{4-w_l}\right)
 M_{0,s}^{\,\sum_{\substack{l\\\mathrm{occurrences}}}(w_l-4)+\xi}
   = M^\xi M_{q,s}^{\,\sum_{\substack{l\\\mathrm{occurrences}}}(w_l-4)+\xi}.
                                                                    \tag{4}
$$
Use a fixed upper bound $\Delta$ on the original and
correcting tops and take $B=1+\max(\Delta-4,0)$.
The number of occurrences is at most $|I|$. Use
$\xi\le1/10$, spending an arbitrarily small fraction
of $\delta$ on each of the finitely many factors in
this calculation, including the already entered
vectors. The factors $P_q^C$ cost an arbitrarily
small further power of $M$ by Inverse §1. This proves
the first range of (3) at ordinary placement.

At $q$ an entry of cover $m$ reads an original or
correcting profile within the larger ball of radius
$C a_q$. A diagonal profile derivative has the same
property. Thus the former roots lie within
$C(1+m)b_q a_q$ of $o$. Their sum costs at most
$C(1+m)^4 b_q^4$. Use a spare unit at the output of
Products (6) as in Limits §3, then adjoin $o$ and
reassign the entry as in Generation §3. The bounded
extension from a contributing descendant to $o$ and
the fixed root change cost at most a further $P_q^C$.
This proves the bound for the one-root array at $q$.
The same argument with the possible cell count of
Limits §3 costs a fixed polynomial in $1+m$ within
the same spare unit.

## 3. The forced recursion below the cluster

Every original coefficient satisfies Products (5) at
**all** levels. At and above its reference this is
the cancellation of the lifted $z_s$ in Products (4).
Hence below $q$ there is no new projection or source
to prescribe. Reassigning the roots in §2 changes
placement and frame only. In the placement of
Generation (4) one may give the entire share to the
common parent, since all inputs now have that parent.
Use the same choice for every subset. The forcing in
the equation on $I$ comes only from partitions into
proper nonempty subsets. The linear part is the
one-root $T_s$ without a sum over children.

Assume the construction has been made for the proper
subsets of $I$. Temporarily omit $d_I$. The bound at
$q$ follows from §2. If the partition has $m\ge2$
parts $I_l$, then by (1)
$$
 \sum_{\substack{1\le l\le m\\\mathrm{parts}}}\theta_{I_l}
           -\theta_I\ \ge\ 2(b+3/4)-(b+5/4)=b+1/4 .
                                                                    \tag{5}
$$
For the forcing $B_s(I)$ of Generation (4), (3) on
the parts and Products (7) give for every $\xi>0$
$$
 \begin{aligned}
 |B_s(I)|&\le C_\xi P_q^C M^\xi M_{s+1,q}^{-\theta_I}
       \le C'_\xi M^{2\xi} M_{s,q}^{-\theta_I}.
 \end{aligned}
$$
Use the individual loss $\xi/n$ on each part and
$P_q^C L_{s+1}^{\theta_I}\le C_\xi M^\xi$ for the
single step by Short (1)–(2) and the schedule of
Generation §2. For a singleton there is no forcing.

Adding $-\eta_I O(d_I,\psi_I)_o$ now changes the
coefficient on $I$ by the negative single-field
sequence with this vector. Indeed every other source
entry within $I$ would repeat some variable. Neither
$B_s(I)$ nor any proper subset changes. Use Inverse
(3) with $\varpi=\varpi_I$, $\theta=\theta_I$ and
the bounds just found for the initial value and the
forcing. This determines $d_I$ and proves (3) below
$q$, taking $2\xi$ and the loss of Inverse together
smaller than $\delta$. Section 2 applies again at and
above $q$. This is induction in the number of labels
with estimates for **each** positive loss. All choices
of $d_I$ solve the same finite linear equations
independently of that loss. $\square$

The unscaled coefficient on all original labels has
multiplier $M^{4-w_{\mathbf n}}$ in this calculation.
The rescaling concerns the test coefficients only.
It has changed neither the field normalization nor
the fitted density. Equations (3) do not assert a
free expansion of this coefficient.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
