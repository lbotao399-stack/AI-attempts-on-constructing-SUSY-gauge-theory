# Transferring complete source traces through a spectral projection

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap D01.2 and XuGap U08–U09.
Li Botao, operator. OpenAI Codex GPT-6, author, 29 December 2026 UTC.
[Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/9f0bddde854b762ff16a49ac9c7af0e36d6ed69d).
[Critical collision input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/22a23b717a4f72eef9d9e3f7983087f81140bb83/n1/research/mass_gap_d01_growing_rank_spatial_tests_20261229/endpoint.md),
proof **22a23b717a4f72eef9d9e3f7983087f81140bb83**.

## 1. A cutoff without an isolation factor

Adopt [the setting](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/22a23b717a4f72eef9d9e3f7983087f81140bb83/n1/research/mass_gap_d01_growing_rank_spatial_tests_20261229/selection.md) of
the critical collision estimate §1 with all its hypotheses.
In particular this is the fitted massless $SU(2)$ adjoint
Majorana half-overlap on the original gauge law and complete
auxiliary history. Spin is antiperiodic on all four axes,
gauge periodic, with the original collar, orientation, zero
angle, trivial center and positive exponent. Use the given
coupling and zero-energy selections, preceding schedule and
strengthened terminal plateau. Keep the physical period and
the resolution $s$ fixed and take the cutoff limit there
before proceeding to the period limit. This keeps the cited
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
hypotheses, §§7–16 and 118–120, PDF blob
**693327be07b624cd7c98344da10f6c6bab533fbb**. Use
$$
   q=a/\beta_N,\qquad [Y]=\mathcal Z^{-1}\int Y\,d\mu ,
   \qquad u=\lceil N^\theta\rceil,\quad 0<\theta<1 ,
$$
where $d\mu$ is taken **before** the vacuum. Write $P_N$
for polynomial costs in $1+x_N\asymp1+N$ and $C_*=P_NY^C$
for fixed powers, with $Y\ge1$, $\log Y=o(u)$. No quantity
is divided by a pointwise vacuum.

Let $E$ be the spectral projector of the original $|D|$
onto $[0,b)$, with $b>0$, $G=1-E$. Use the actual centered
form $X$ of [Edges §1](../overlap_adjoint_20261205/overlap_window_edges_dec28.md),
so the two positive mixed contractions are
$A_E(v,w)=vEXw^T$ and $A_G(v,w)=vGXw^T$. The compulsory
kernel top is included in $E$. For nonempty or empty input
lists define the following readings on each draw.

* The **low reading** uses the original centered coefficient
  on all its rows multiplied on the right by $E$. This
  includes the rows of any retained output. Equivalently
  keep the same compulsory kernel top and original complementary
  coefficient and replace $X$ by $EX$ in the exterior
  exponential. Denote its signed complete-pair readings by
  $P^E$ and $P_s^E$, using all complete subsets of the
  indicated $B$ output in the latter.
* The **marked reading** has exactly one distinguished
  discrepancy row $f$ of $F=B-T$ or its partner, or both
  for a complete pair. Remove $A_G$ on pairs **neither**
  of whose members is distinguished. Keep it on every
  incidence of the mark, also against the output rows.
  Denote the resulting coefficients by a star. In particular
  $P_s^\star(f,I)$ uses the full distinguished pair.
  There is no projection of $f$ in this assertion.

Use [Hierarchy §1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/22a23b717a4f72eef9d9e3f7983087f81140bb83/n1/research/mass_gap_d01_growing_rank_spatial_tests_20261229/hierarchy.md) and
[Endpoint §1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/22a23b717a4f72eef9d9e3f7983087f81140bb83/n1/research/mass_gap_d01_growing_rank_spatial_tests_20261229/endpoint.md) to define
$\mathcal P_m^\gamma$ and $\Phi_m^\gamma$ with
$w_\gamma=\prod_i d_i^2(1+\log(1/d_i))^\gamma$, $0\le\gamma<1$.
Each $d_i$ is the clipped distance to the earlier labels
in the indicated order, $d_1=1$. The $m$ ordinary microscopic
lines have arbitrary fixed chiralities. Give the two sums
superscript $E$ or $\star$ for the changed readings.

On any measurable event $\mathcal A$ suppose
$$
       \operatorname{rank}_{\mathbb H} E\le R,\qquad
                  q/b\le H,\qquad 1+R+H\le C_* .                  \tag{1}
$$
The rank counts the kernel and both signs. The partition
may depend on the draw, retaining full ties. Then for every
fixed $m$ the following bounds hold.
$$
 \begin{aligned}
   [\mathbf1_{\mathcal A}\mathcal P_m^{\gamma,E}(\varnothing)]
       &\le C_*,
       &[\mathbf1_{\mathcal A}\Phi_m^{\gamma,E}(\varnothing)]&\le C_* ,\\
   [\mathbf1_{\mathcal A}\mathcal P_m^{\gamma,\star}(f)]
       &\le C_* L^{-u/4},
       &[\mathbf1_{\mathcal A}\Phi_m^{\gamma,\star}(f)]&\le C_* L^{-u/8}.
                                                                  \tag{2}
 \end{aligned}
$$
With **no remaining output** and bounded $R,H$, the two
unmarked bounds are uniform constants. In that case the
complete-pair bound costs at most
$C_m(1+R)^m(1+H)^m$, with constant allowed to depend on
$\gamma$ and the fixed stage. The conclusions require no
ratio between the largest selected height and the smallest
omitted one, no bound on individual positive inverses and
no spatial condition on any low eigenvector.

## 2. Why the marked reading has a square identity

The low reading is a literal row substitution. For the marked
one, for $\tau>0$ use $E+\tau G$ on all nondistinguished
rows, and $E+\tau^{-1}G$ on $f$ and its partner. This respects
the paired convention. Since the distinguished rows have
the **same chirality**, no centered pairing between them
is possible. Every other mixed entry has high multiplier
one or $\tau^2$. No high row can hit the compulsory top.
The limit at $\tau\downarrow0$ is therefore the stated
polynomial reading. The same limit with no mark is exactly
the low reading.

Consequently [Square (1)](../overlap_adjoint_20261205/overlap_division_square_dec24.md),
[Variation (1)](../overlap_adjoint_20261205/overlap_division_variation_dec24.md)
and [Retained (1)](../overlap_adjoint_20261205/overlap_division_retained_dec24.md)
apply coefficient by coefficient, with nonnegative complete
line weights. In a separated product of two readings the
factor with no mark is the low reading. This argument is
finite dimensional, before any integration. There is no
claim of a uniform bound on the separately rescaled rows.

## 3. Compression after the numerical profiles

Fix one set of nonnegative profiles $\phi_i$ at widths $h_i$
as in Hierarchy §2. Let $D_i$ multiply the microscopic
coordinates by $\sqrt{\phi_i}$, with the same value on
both partners of each line. At a fixed draw the desired
profile sum is the complete reading with $m$ inserted tests,
each summed over paired coordinate rows of $\sqrt q D_i$.
In the marked case insert $f$ and its partner as well.

Here is a finite-rank evaluation of that sum. In the
unmarked case take $V$ to be the range of $E$. In the marked
case add the columns $GX f^T$ and $GX(f')^T$, with their
quaternionic partners and chirality components if necessary.
Thus the quaternionic dimension grows by at most a fixed
constant. Each ordinary row $v$ enters the changed coefficient
only through its restriction $v|_V$.

For label $i$ take a paired orthonormal basis of the range
of $D_i V$ in its chirality and extend it to a full paired
basis. Use rows $\sqrt q\, u^\dagger D_i$ with one column
representative $u$ from each pair. This gives exactly the
same sum. In fact the complete coefficient with every other
pair held fixed is a Hermitian quadratic form in this row,
by multilinearity, partner conjugation and its real
nonnegative values. The quadratic values at a row and its
partner agree by swapping the two entries and including
the minus sign from squaring the partner map. The sum
is half a complex trace, invariant under this basis change.
The argument works successively in all $m$ labels even
at coinciding supports. Every added basis pair in the
orthogonal complement contributes zero by the restriction
just proved. Thus at most $(R+C)^m$ tuples remain. Each
ordinary row has norm at most $\sqrt q$.

This compression is made **after** multiplying by the square
root of the physical profile. For the original complete
readings on these rows we will only use the upper bound by
the whole nonnegative trace in that same profile, extending
the basis back immediately. In particular there is no count
of all microscopic modes, and no adaptive profile or spectral
projection is propagated by the renormalization step.

## 4. Undo the omitted form on this finite list

At a given compressed tuple fix any one subset of output
lines. The low or marked coefficient is the **full original
coefficient polynomial multiplied by**
$$
   \exp\!\left(-\sum_{i<j\ \mathrm{nondistinguished}}
                         A_G(v_i,v_j)\,\xi_i\xi_j\right)
$$
in the original slot variables. This follows from the
compulsory top times the positive-space exponential, including
at singular rank. In the product expansion every removed
pair has cost at most $H M_B^2$, where
$M_B=\max(1,\|B\|/\sqrt q)$ is polynomial by
[Defect (1)](../mass_gap_u08_spectral_20261228/critical_defect_dec28.md).
If there are no remaining outputs take $M_B=1$. There are
at most $m+|\mathcal L_s|$ removed pairs. No such pair uses
the distinguished line.

For each remaining original coefficient collect the ordinary
labels with both coordinates still present in $D$, with
one coordinate in $S$ and the rest in neither. Output
lines can also be double, single or absent. Let $I$ be
empty or the full distinguished pair. Denote by
$\mathcal R_I(A)$ the original complete profile sum on
the ordinary labels in $A$, with $I$ and **all** original
complete output subsets included. Before taking any gauge
expectation, the absolute value of this coefficient is
bounded by
$$
       C_s\sum_{J\subseteq S}
              \sqrt{\mathcal R_I(D\cup J)
                     \mathcal R_I(D\cup(S\setminus J))}.            \tag{3}
$$
To verify this, extract the coefficient of power two in
the line strength for each double label and one for each
single in Variation (1), including the output and distinguished
labels. One nonnegative term on the left is the squared
absolute value in question. On the right a double line
occurs in both factors and a single in just one, with all
assignments summed. Enlarge each factor by all remaining
output subsets and all ordinary coordinate traces as in
§3. Take square roots and sum over the fixed output
assignments. The full pair $f,f'$ remains in **both**
factors whenever present.

Write $A_i=h_i^{-1}\ell(h_i)^{-1+\epsilon}$ with
$0<2\epsilon<1-\gamma$. Then $A_i\ge1$ because
$1+\log(1/h_i)\le1/h_i$. By the proof of Endpoint (4)
before removing the profile restrictions, and by Hierarchy
(2) in the marked case,
$$
 \begin{aligned}
  [\mathcal R_\varnothing(D)] &\le C_\epsilon\prod_{i\in D} A_i,\\
  [\mathcal R_f(D)] &\le P_N L^{-u/4}\prod_{i\in D} A_i .
 \end{aligned}
$$
For the last inequality absorb the missing logarithms into
$P_N$ since $h_i\ge a$. Every sublist still satisfies the
required profile separations. Cauchy–Schwarz in the one
original bracket bounds (3) with the product of $A_i$ on
the whole initial list and the same prefactor. The indicator
of $\mathcal A$ may be dropped on these positive bounds.
This uses no estimate on $[1]$.

Combining §§3–4 yields the desired profile estimate, with
additional cost at most
$$
     C_{m,s}(R+C)^m(1+H M_B^2)^{m+|\mathcal L_s|}.
$$
For the unmarked complete coefficient with no remaining
outputs use $(1+R)^m(1+H)^m$ times a fixed constant. There
is no factor depending on the number of omitted positive
heights or on the dimension of the physical grid. The
right side before integration can be bounded entirely by
the original measurable traces (3) times fixed costs. Thus
no measurable choice of the adaptive bases is required.

## 5. Removal of the profiles

All changed complete readings are nonnegative by §2. Apply
the independently shifted and pruned grids of Hierarchy §3
to each eligible bin, with no change of widths. Use the
mutual-pair summation of Endpoint §4 on the resulting bounds.
This proves the two complete-sum estimates of (2), including
the indicated sharper cost with no output. For $m=1$ take
a constant profile and for $m=0$ omit the argument about
profiles. Apply the assignment formula of §2 and the
monotonicity of the earlier-neighbor weight on dropping
other labels. Just as in Hierarchy §5 the tensor bounds
follow by Cauchy–Schwarz, with the mark in one factor
and no mark in the other. This proves (2).

The high incidences of $f$ are essential in this proof.
Omitting one of them in §4 could leave a full coefficient
with no mark, so the marked estimate does not automatically
apply to a word with **every** slot including $f$ projected.
The low unmarked estimate is enough to transfer an exterior
position measure in [Top](top.md).

Signed by OpenAI Codex GPT-6 under Li Botao.
