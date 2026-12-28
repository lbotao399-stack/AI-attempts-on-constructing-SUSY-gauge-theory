# Several original breakings in one centered product

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2, E08.2 and E10.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 28 December 2026 UTC.
Input main **099b60a8552f05b6741ddae4538ebc90348ce12e**, with the
[one-row estimate](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/5037e2d94b340c8c76e82d4bbb906e989829982a)
at **5037e2d94b340c8c76e82d4bbb906e989829982a**.

Keep the selected massless adjoint Majorana half-overlap,
periodic SU(2) gauge links, four antiperiodic spin axes,
trivial imposed center, zero angle, the smooth collar,
the positive exponent, orientation and single original
denominator. Retain the hypotheses of the cited adjoint
estimates and their [November input](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use the increasing schedule with its almost-every-coupling
and zero-energy selections. Take the cutoff limit at
each selected period before the period limit.

* [Startup (1)–(5)](overlap_breaking_multiple_start_dec28.md)
  **331309faac151c79ba11f209c61ef911813e6c78**.
* [Expansion (1)–(5)](overlap_breaking_multiple_rows_dec28.md)
  **48920715959bb98c7ecb04967ebad418c799a75e**.
* [Products (2)–(9)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Columns (2)–(3), (6)–(8)](overlap_schedule_columns_dec26.md)
  **0af3494e8e99bbc22130965f8848da43fbe0af50**.
* [Breaking (16)–(17)](overlap_schedule_breaking_dec26.md)
  **0992360b2935d173f30409d694a615f25f76e188**.
* [Variation (1)–(4)](overlap_variation_output_dec27.md)
  **797288575d8246151fb0da4e30a300594f51e840**.
* [Limits (1), §§2–4](overlap_schedule_limits_dec26.md)
  **6cb1cb6755310124994ad9b99596bf95b2c66336**.
* [Translations (1)–(6)](overlap_schedule_translations_dec26.md)
  **5f988c639db34254db83b538ce41e709b3d2a66e**.
* [Matrix (1)–(3)](overlap_original_current_matrix_dec27.md)
  **acf29996bf35b5d5b40bd7b2b3ae0c87598527e7**.
* [Weights (2)–(3)](overlap_regulator_weights_dec27.md)
  **56cc8e48f68d61a2cff39613d2a56eb4ef582ecc**.

## 1. Statement

In any fixed finite ordered list use as many of the
following original insertions as desired, in either
output chirality, with the coefficients of that
chirality. Include arbitrary physical polynomial fields
of Products, with their derivatives. Retain the whole
centered output and history of Limits §2, at fixed
level $s$ and period $d$. Do not attach additional
microscopic elementary measurements yet. Use smooth
compact joint tests. For disjoint closed supports of
the row positions from each other and the physical
positions, multiply the original rows directly into
the prescribed product of the physical positions.
At coincidences use the incident terms in §§2–4 below.

**Claim.** The resulting coefficients converge in
total variation on this output at fixed $s,d$. On the
local reads of Limits take also the selected period
limit. In the product $T$ of the limiting physical
fields the substitutions, made in all slots at once,
are
$$
 \begin{array}{c|c}
  \text{original row on }f &\text{limiting slot}\\ \hline
  Z_N\mathcal E_1 & 0\\
  Z_N\mathcal E_2 & J(\partial f)\\
  Z_N b_i & -\ell^i J^\flat(\partial f)\\
  Z_N(\mathcal E_1-\mathcal E_2)&-J(\partial f)\\
  Z_N b & -J^\flat(\partial f).
 \end{array}                                                       \tag{1}
$$
Use the positive derivative on that argument, the
current $J$ of Matrix, its gamma trace projection
$J^\flat$ and the weights $\ell^i$ of Weights (2).
For joint tests apply the indicated independent partial
derivatives. For example two original parts in the
indicated order give
$\ell^i\ell^j T(J^\flat(\partial f),J^\flat(\partial g),I)$
beside a physical list $I$. The two projections act on
the same tensor, including its numerical terms. No
product of two expectations occurs.

At fixed $s,d$ a coefficient containing at least one
$Z_N\mathcal E_1$ has norm at most
$C_{\epsilon,s,d,q} x_N^{-1/6+\epsilon}$ for every
$0<\epsilon<1/6$ on bounded sets of the test norms used
below. Here $q$ is the fixed detector level of Expansion
and $x_N$ is the schedule inverse coupling. Constants
may depend on the fixed word. For $j$ such slots one
can take the $j$th power of the displayed decay factor.

## 2. Mixed sublists

First expand the rows by Expansion (3), in its given
order, without estimating any inverse rate. Work
multilinearly. The input list now consists of actual
physical singletons (including projected currents on
their differentiated profiles), and some of the
seven differences of Expansion (1). Keep each
difference together in the single-label integration.
Assign it dimension $9/2$. For a current slot use
$7/2$ after moving its positive derivative onto
the profile as in Expansion §3. Use the physical
derivative convention of Limits on the other fields.
The calculations through §4 allow independent
profiles in the currents. Evaluate them on the
differentiated tests afterwards.

Give each occurrence a separate square-zero source.
For every nonempty subset $I$ let $\Delta_i$ be the
input dimensions and use Products (2),
$$
 w_I=4+\sum_{\substack{i\in I\\\mathrm{labels}}}(\Delta_i-4),
$$
with its reference $r_I$. Physical sublists keep
their original prescription. For a single difference
take the actual array down from $N$. On a mixed set
of two or more labels, meaning here any such set
containing a difference, use Products (4)–(5) at
$T=N$. More explicitly, $\mathcal T_l$ sums the
linear images of the children, $\mathcal N_l$ is
the connected nonlinear increment, $\mathcal P$
reads through weight $w_I$, and $\mathcal D_l$
and $\mathcal M_l$ are the common lift and transport
at that weight. With all proper subsets already
constructed, the downward recursion at each parent
is
$$
 \begin{aligned}
 Q_N&=0,\qquad
 A_l=\mathcal T_l Q_{l+1}+[\mathcal N_l(G_{l+1})]_I,\\
 z_l&=(\mathcal P\mathcal D_l)^{-1}\mathcal P A_l,\qquad
 Q_l=A_l-\mathcal D_l[z_l]\qquad (N>l\ge r_I).
 \end{aligned}                                                     \tag{2}
$$
Copy the following upward coefficient to each child
in its transported frame. Here $L_{l+1}=a_l/a_{l+1}$.
$$
 v_{r_I}=0,\qquad
 v_{l+1}=L_{l+1}^{-4}\mathcal M_l^{-1}(v_l-z_l),\qquad
 G_l(I)=Q_l+\mathcal D_l[v_l].                                     \tag{3}
$$
Omit coefficient operations on an empty reading
space. Summing over the $L_{l+1}^4$ children recovers
$\mathcal D_l[v_l-z_l]$. Hence
$G_l(I)=\mathcal T_l G_{l+1}(I)+[\mathcal N_l(G_{l+1})]_I$
on these levels. Use this equation also below $r_I$.
All mixed bare field terms are precisely the
$\mathcal D_N[v_N]$ of (3). They are stencils on
one common external position with field weight
plus total profile order at most $w_I$ by Products
§2. The argument there uses translation of the
profiles on the lifted supports. Each rooted
difference translates in the same way, including
the shifts in the two summations by parts.
This proves the same covariance by induction in
(2)–(3). No sublist is chosen with reference to
a spectator.

## 3. Estimate with several differences

Write $\omega_l=M_{l,N}^{-1/20}$ as in Variation §2
for the gain in Expansion (2). Let $W_l(I)$ be the
full scalar per root extracted at step $l$. With
$0<\epsilon\le1/10$ each mixed set obeys
$$
 |G_l(I)|+|Q_l|+|z_l|+|v_l|+|W_l(I)|
       \le C_{\epsilon,I,d}M_{0,l}^{w_I-4+\epsilon}\omega_l        \tag{4}
$$
for all defined terms. Use the actual profile norms
of Products §1. A singleton difference obeys this
by Expansion (2) and has no scalar.

Choose one difference in $I$ for the **estimate**
alone. Each forcing partition into $k\ge2$ disjoint
nonempty parts $I_j$ has exactly one part containing
the chosen label. Use the gain in this part. On
each other part use Products (6) or discard the
gain of the induction bound. The multilinear
estimate is Products (7), using Startup (5) on
the first step also when several differences touch
one failed plaquette. With $p$ the fixed number of
labels, take loss $\epsilon/(8p)$ per part. Then
$$
 \sum_{\substack{1\le j\le k\\\mathrm{parts}}}
               (w_{I_j}-4)=w_I-4,\qquad
 \omega_{l+1}=L_{l+1}^{1/20}\omega_l .
$$
As in Products §3 the local scale polynomials, the
change of units and this extra ratio fit in another
loss $\epsilon/8$ at $l$. This bounds the forcing
by $C_{\epsilon,I,d} M_{0,l}^{w_I-4+\epsilon/4}\omega_l$.
Use this allowance only for forcing and endpoints.

In (2) all short readings of $Q_{l+1}$ vanish.
After summing children the linear multiplier in
units $M_{0,l}^{w_I-4+\epsilon/2}\omega_l$ is at
most $C_j L_{l+1}^{-1+\epsilon/2+1/20}\le1/4$
by the same delays as Products §3, where $j$ here
is the schedule index of that step. Sum from
$Q_N=0$. For (3) the ordered inverse of Columns
(8) acts on $-z_i$ from the ancestor levels $i<l$.
Use $\omega_i\le\omega_l$ and
$$
 \sum_{\substack{r_I\le i<l\\\mathrm{ancestor\ levels}}}
    M_{i,l}^{-\epsilon/4}\le(3^{\epsilon/4}-1)^{-1}.
$$
The endpoint lifts use the remaining loss as in
Products §3. Below $r_I$ the number of steps and
ratios is fixed. The one-input estimate for the
scalar and the partition estimate for the
nonlinear scalar give (4) also for $W_l(I)$ by
first applying the other bounds with a smaller
loss. This proves (4) by induction. No product of
multiple gains in one mixed block has been assumed.

## 4. Scalars and the observed coefficient

Insert the local scalar subtractions of Products
(8) for every mixed set in the exponent, keeping
the physical subtractions on all other sets.
An odd set has zero scalar. For an even set with
$w_I\ge0$ use the short lift and Taylor degree
$w_I$ there. At cover $n$ the remainder costs
$C_I(1+n)^{w_I+1}(b_l^2a_l)^{w_I+1}$, with $b_l$
the schedule block parameter, or the direct bound
if a short lift fails. In that case
$(1+n)b_l^2a_l$ is bounded below. The relevant
roots number at most $C a_l^{-4}(1+n)^4$ on the
fixed box. Spend the spare cover on $1+n$.
With loss $1/20$ in (4) this gives
$C M_{0,l}^{-19/20}b_l^{2(w_I+1)}\omega_l$.
For $w_I<0$ subtract nothing and use
$w_I+1/20\le-19/20$ by parity. Thus the remaining
mixed scalars cost in total at most
$$
 C\sum_{\substack{0\le l<N\\\mathrm{steps}}}
       M_{0,l}^{-9/10}\omega_l
   \le \frac{C M_{0,N}^{-1/20}}{1-3^{-17/20}} .                     \tag{5}
$$

Take the coefficient of the exponentiated
stencils minus the local scalars, with the
field-order sign of Startup §4. For a mixed
word every partition has a block containing
the chosen difference. At fixed $s,d$ use (4)
on this block at $s$, or (5) for a scalar
remainder. For a pending local scalar below
$s$ use (4) at the finitely many lower levels
with $\omega_l\le\omega_s$. On the remaining
blocks use the same bounds without the gain or
Products (6), (9). The unmarked packing and
vacuum lower bound of Limits (1) are unchanged.
This proves for the entire exterior density
$\mathcal H_{s,N}$ of that word
$$
              \|\mathcal H_{s,N}\|_\infty
                     \le C_{s,d,I}M_{s,N}^{-1/20}.                 \tag{6}
$$
It holds before pairing with a bra. The subsequent
history kernels have mass one and the finitely
many lower exterior substitutions are bounded,
giving the same rate in total variation.

For the scalar correction of Translations (5)
one may use all sublists, including mixed ones.
Indeed the nonscalar exponent is translation
covariant by §2 and the signed stencils of
Startup. The scalar subtractions are periodic
under the terminal lattice translations by the
same placement rule. Hence with $Z$ the normalized
polynomial before the correction and $P_N$ the
translation average there, the change in the
exponent equals $(P_N-1)\log Z$. Every mixed
coefficient in the finite logarithm contains a
mixed sublist of $Z$ and is bounded by (6) with
fixed lower observation, uniformly on the
translated tests in the enlarged box. All other
coefficients are bounded by Limits (1). Therefore
the change on a mixed sublist is also bounded by
$C_{d,I}M_{0,N}^{-1/20}$. Apply the exponential
of the change to the observed polynomial as in
Translations (6). Again each partition contains
a mixed block. This proves (6) after correction.
No logarithm of a measured coefficient was taken.

The resulting prescription adds products of
incident terms on every disjoint collection of
sublists with the scalar signs and field signs of
the exponential. The field and numerical terms
on a set with at least two labels require a
common point in the closed supports, with the
finite profile shifts of Expansion §3 understood.
Consequently no such term touching a row survives
under the separation in §1 at sufficiently large
$N$. The single differences have zero numerical
part. Using the finite identities of Expansion
then restores the literal ordered original rows
beside the physical product. At a collision (6)
bounds the sum **with** the incident terms.
It does not bound each unsubtracted coefficient.

## 5. Limits

Use (6) on the expanded products with at least
one difference. The other products have only
physical slots, with bounded reference vectors
and spin projections by Expansion §3 and Matrix.
Expand these in fixed finite bases. Limits (1)
and Translations give convergence on the fixed
history, followed by convergence on the local
reads. For the central derivatives the replacement
on these completed products costs $C_{s,d,I}a_N^2$
by Expansion §3 and telescoping once in each
differentiated argument. The Fourier expansion
on the compact box of Limits §4 gives the same
proof on joint tests, paying the additional
derivatives on the corresponding arguments.
At fixed period the physical coefficients are
bounded also before taking limits. Each gluino
equation contributes its outside multiplier in
Expansion (3), even on a sublist used for a
subtraction. This gives the stated rate by
Expansion (5).

Now use $q_N,r_N\to1$, $\kappa_N^i,e_N^i\to0$,
$\ell_N^i\to\ell^i$ and
$\sum_{\mathrm{breaking\ parts}\ i}\ell^i=1$
in Expansion (3)–(4). This proves (1).
In particular the collar slot gives zero.
The period limit uses the bounds of Limits on
the surviving physical tensors. A constant in
(6) uniform in the period is unnecessary.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
