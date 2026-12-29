# Sharp opposite comparison with a spectral vacancy and no spatial test

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap D01.2 and XuGap U08–U09.
Li Botao, operator. OpenAI Codex GPT-6, author, 29 December 2026 UTC.
[Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/9f0bddde854b762ff16a49ac9c7af0e36d6ed69d).
[Critical collision input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/22a23b717a4f72eef9d9e3f7983087f81140bb83/n1/research/mass_gap_d01_growing_rank_spatial_tests_20261229/endpoint.md),
proof **22a23b717a4f72eef9d9e3f7983087f81140bb83**.

## 1. Statement

Use [Compression](compression.md) and [Top](top.md),
including the original choices and source assumptions. Write
$f$ for an actual plus discrepancy row of $F=B-T$,
$w$ for a minus row of $B,T$ or $F$ as in
[Mixed §1](../mass_gap_d01_sharp_lines_20261229/mixed_rows.md).
The reversed signs are allowed. Use the original centered
ket with all remaining output rows of $B$ and let
$$
       \mathcal D(f,w)=\sum_{c,d\ge0}
                \|\mathcal W_s(f E_c,w E_d)\|.
$$
The subscripts here name whole height projectors, while
$E$ without a subscript continues to mean the whole
$[0,b)$ projector. Fix $b\le C a$, $q/b\le C_*$ and
$\delta>0$. On the measurable event
$$
       \mathcal A=
       \{\,|D|\text{ has no height in }(q a^{2+\delta},b)\,\}
$$
we claim
$$
                   [\mathbf1_{\mathcal A}\mathcal D(f,w)]
                          \le\epsilon_N ,                         \tag{1}
$$
where $\epsilon_N$ is rapid in $1+x_N$. There is **no
assumption on spatial profiles, visibility, the number
of low lines or the spacings inside the low group**. The
event does require a spectral vacancy of the indicated
size. This is a comparison estimate. No probability of
the event or smallness of the comparison word is asserted.
Telescope to compare $B,B$ with $T,T$ on this event.

The part with $\max(c,d)\ge b$ is already rapid on the
whole law by Mixed (1). More explicitly apply it with
threshold $q$, retaining the $P_N L^{-\eta u}$ rate
for some $\eta>0$ as in
[Opposite §3](../mass_gap_d01_separated_low_frames_20261229/opposite.md),
and pay $\max(1,q/b)$. It remains to bound $c,d<b$.
Both external slots in this rectangle are in $E$. Thus
the only high pairs in a centered coefficient here lie
between remaining output rows. Their absolute prices
are bounded by $C_*$. We first treat bounded low rank.
The final step removes this bound.

## 2. The prices of the last observed pair

Keep the counts and $M$ of Top §2 and write $m=n_+$,
$n=n_-$. If either is zero the low rectangle vanishes.
Put $B^0=B/\sqrt q$, $f^0=f/\sqrt q$ and $w^0=w/\sqrt q$.
Let the quaternionic singular values of $B^0 U_\pm$,
from the full retained rows of the corresponding sign,
be $s_{i,\pm}$ in decreasing order, padding with zeros.
Both members of a pair of complex singular values are
represented once. If either restriction has deficient
column rank the **top** with one external row on each sign
is zero. Indeed that sign has complex deficiency at least
two. Lower terms, on every rank, have already been paid
by Top (1), since on $\mathcal A$,
$\Delta_0/\rho^2\le a^\delta$ at $\gamma=0$.

Assume full column rank on both signs. Use
$$
   D_\pm=\prod_{i=1}^{n_\pm}s_{i,\pm}^2,\qquad
   R_\pm=\prod_{i=1}^{n_\pm-1}s_{i,\pm}^2,\qquad
   C_\pm=(D_\pm R_\pm)^{1/2}.
$$
The leading $2n_\pm-1$ complex singular values have product
$C_\pm$. Expansion at the single external row bounds the
absolute top sum, including any already peeled high output
edges, by
$$
      C_* M C_+ C_- \|f^0 E\|
       = C_* \sqrt{M R_+ D_-}
                   \sqrt{M D_+ R_-}\,\|f^0 E\| .                 \tag{2}
$$
Indeed use the exterior norm on the remaining restricted
$B^0$ rows and the row norm on each of the two projected
external rows, absorbing $\|w^0\|$ and the finite number
of low heights.

For the first square, measure one microscopic complete
plus line and take $m-1$ retained plus pairs and $n$
retained minus pairs in the low reading. Rotate the
retained rows to left singular coordinates. Choose all
retained directions except the last plus pair. For the
microscopic line take the adjoints of the corresponding
last right plus pair in the physical space, scaled by
$\sqrt q$. The top determinant gives exactly $M R_+ D_-$.
Each such adaptive choice costs at most the whole positive
one-line trace summed with the retained output. To see this,
sum the squared coefficient norm over all retained slots
as in Variation (1) or use the following exterior identity.
At any prescribed number of complete output pairs the sum
of their oriented products is the corresponding exterior
power of the sum of the paired two-forms divided by the
factorial. This sum of two-forms is invariant under a paired
unitary change of the output rows. Different chiralities
are rotated separately. The microscopic sum is a positive
trace as in Compression §3. Thus on this bounded-rank
full-column part $\mathcal B$ of $\mathcal A$,
$$
     [\mathbf1_{\mathcal B} M R_+ D_-]\le C_*                    \tag{3}
$$
by Compression (2) with just one ordinary label.

## 3. The distinguished pair sees the other square

Use the **marked** reading of Compression with the full
pair $f,f'$ and one microscopic complete **minus** line.
Keep $m-1$ retained plus pairs and $n-1$ retained minus
pairs. In the minus frame choose all but the last singular
pair of the retained restriction, filling it with the
corresponding microscopic right pair in $E$ as in §2.
Let $V$ denote these $2n$ normalized rows restricted
to the combined minus columns in kernel and singular
order. Its determinant modulus is $R_-$, and
$$
   \|V^{-1}\|\le J,\qquad
        J=\begin{cases}
             1 & n=1,\\
             \max(1,1/s_{n-1,-})& n>1 .
          \end{cases}
$$
In the plus frame omit the $i$-th singular pair of the
retained restriction and use the distinguished pair
instead. Denote the resulting full marked complete
coefficient by $Q_i^\star$. For each $i$ it is nonnegative,
and bounded by the same one-microscopic-line trace
$\mathcal P_1^{0,\star}(f)$ by the rotation and positivity
argument in §2 and the limit in Compression §2.

Here is the effect of the high incidences which cannot be
dropped in this trace. Write $U$ for the $2m$ normalized
plus rows on the combined plus columns. Use coordinates
$[K_\pm,L_\pm]$ for the physical columns spanning the
combined spaces, with kernels first. Write $U_K,U_L$
and $V_K,V_L$ for the corresponding restrictions.
Let $Z$ be the positive mixed block in these coordinates,
with singular values $z_j$ twice each. The modulus of the
augmented determinant for the marked reading, multiplied
by $p_\perp q^{k_++k_-}$, is
$$
 Q_i^\star=p_\perp q^{k_++k_-}
 \left|\det
    \begin{pmatrix}
       U_L Z V_L^T + T_G & U_K\\
       V_K^T & 0
    \end{pmatrix}\right|.                                         \tag{4}
$$
This is the same compulsory determinant as in Top, before
removing the high incidences. The only nonzero rows of
$T_G$ are the two distinguished ones, with entries
$q A_G(f^0,v)$ and its partner on the normalized minus
rows before restriction. In particular $\|T_G\|\le C_*$
by (1) of Compression. The distinguished row and its
partner have the same sign, so there is no high pair
between them.

Right multiply on the first $2n$ columns by $(V^T)^{-1}$.
The lower block becomes $[1,0]$. Expansion on those
compulsory rows removes all columns of the minus kernel,
including the corresponding part of the perturbation.
On the remaining positive columns multiply by $Z^{-1}$
and reorder. Restoring the two determinant factors gives
$$
 Q_i^\star=M R_-\, |\det(U+\mathcal E_i)|,\qquad
    \|\mathcal E_i\|\le C_*\Delta_0 J,                            \tag{5}
$$
where $\mathcal E_i$ has only the two distinguished rows
and no kernel columns. Indeed $\|Z^{-1}\|\le2\Delta_0$.
For $r=0$ the empty positive block leaves no perturbation.
There is no inverse on either kernel. This calculation
does not put a spectral mask on the marked argument of
the original trace.

Rotate the combined plus columns back into the right
singular frame of the retained restriction. Let $a_i$
be the Euclidean norm of the restriction of $f^0$ to
the omitted quaternionic line $i$. Before the perturbation,
the two distinguished rows on that pair are a $2$ by $2$
matrix with both singular values $a_i$ by paired reality.
All other rows occupy their indicated diagonal pairs.
Expansion on those rows and the elementary singular-value
perturbation inequality therefore give
$$
  Q_i^\star\ \ge\
     M R_-\left(\prod_{j\ne i}s_{j,+}^2\right)
                       (a_i-C_*\Delta_0 J)_+^2 .                 \tag{6}
$$
Nothing requires the perturbation itself to be diagonal.
Since $s_{i,+}\le C_*$, $a_i^2\le
2(a_i-C_*\Delta_0 J)_+^2+2(C_*\Delta_0 J)^2$ and
$\sum_i a_i^2=\|f^0 E\|^2$, it follows pointwise that
$$
 M D_+ R_-\|f^0 E\|^2\le
 C_*\mathcal P_1^{0,\star}(f)
       + C_* \Delta_0^2\,M D_+ R_- J^2 .                          \tag{7}
$$

## 4. Two microscopic minus lines pay for the inverse

For $J=1$ the last unmarked product is bounded by the
one-line low trace on the minus sign, exactly as in §2.
For $J>1$,
$$
       M D_+ R_- J^2=M D_+\prod_{j=1}^{n-2}s_{j,-}^2 .
$$
Now fill the last **two** minus pairs with the corresponding
microscopic right pairs in $E$, keeping all $m$ retained
plus pairs and the first $n-2$ minus pairs. This costs at
most the **unweighted** two-line low trace. Its price is
at most $\rho^{-2}\mathcal P_2^{\gamma,E}(\varnothing)$
because the second earlier-neighbor factor is bounded
below by $\rho^2$. Both ordinary labels here have minus
sign. No pairing of two external inverses under independent
measures is involved. This proves
$$
       [\mathbf1_{\mathcal B} M D_+ R_- J^2]\le C_* \rho^{-2}.     \tag{8}
$$
By Compression (2), (7) and (8), the bracket of the second
square in (2) is at most $C_*(L^{-u/4}+\Delta_0^2/\rho^2)$.
Use (3) and Cauchy–Schwarz. Thus at bounded rank the
low-rectangle top alone costs
$$
               C_*(L^{-u/8}+\Delta_0/\rho).                       \tag{9}
$$
In fact (9) holds for every upper bound $\Delta_0$ of
Top §1, with no spatial condition. It only requires one
power of the microscopic penalty. For the lower positive
degrees Top (1) requires two powers per omission. Together
these estimates prove (1) on the bounded-rank class, with
$\Delta_0=a^{2+\delta}$ and $\gamma=0$. The estimates
of (6)–(8) can always be bounded by the indicated original
complete traces before any integration. No random choice
of unitary frames needs a separate probability law.

## 5. Arbitrary rank on the event

Here is the reduction to bounded rank, using the principle
of [the many-line estimate](../mass_gap_d01_mixed_geometry_unbalanced_power_ultrasoft_dec29/d01-actual-many-power-ultrasoft-lines-no-geometry-opposite-payment-dec29.md)
and [the spare-power argument](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/22a23b717a4f72eef9d9e3f7983087f81140bb83/n1/research/mass_gap_d01_growing_rank_spatial_tests_20261229/selection.md).
Let $B_0$ bound the number of **complex slots**, including
the entire finite retained roster, and $K_0=\lfloor B_0/2\rfloor$.
If $k=k_++k_->K_0$ all the coefficients vanish. For any
fixed $s_0$ with at least $s_0$ positive quaternionic lines
of heights at most $q a^\lambda$, $\lambda>1$, select
the first $s_0$ in increasing height order. On this event
write
$$
       M_{s_0}=p_\perp q^k\prod_{i\le s_0}(q/c_i)^2 .
$$
One has
$$
    [\mathbf1_{\rm event} M_{s_0}]
                  \le P_N a^{-(k+2s_0)}.                         \tag{10}
$$
For this bound sum **all** original microscopic complete
labels with $q$ weight, using $k_++s_0$ plus and $k_-+s_0$
minus and no output. By positive trace invariance this
dominates the single choice of the kernel and the selected
positive native pairs. In that choice no other positive
direction can occur and the bounded factors $1-c_i^2$
can be absorbed. For the full unweighted sum take constant
profiles of width $a$ in Hierarchy (2), with the allowed
coincidences. This proves (10), also on an unbalanced
kernel. Sum over the finitely many kernel counts.

Set $D=q/c_{s_0}\ge a^{-\lambda}$. Keep the selected
determinant, bounding a minor of size $j$ by
$\prod_{i\le s_0}(q/c_i)^2 D^{-(2s_0-j)}$ times the row
norms. Every remaining positive pair costs at most $D$
after summing its external projections by orthogonality.
At any cut through a tie the two paired subspaces have
zero cross form. This is just a triangle bound on the
physical whole-tie test as in Selection §4. The absolute
sum is thus bounded by $C_* M_{s_0}D^{-(2s_0-K_0)}$.
Choose $s_0$ large and fixed such that
$$
             \lambda(2s_0-K_0)>K_0+2s_0 .
$$
Then (10) pays this part rapidly, even in absolute
unmarked variation and without a vacancy at any larger
height. On $\mathcal A$ apply it with $\lambda=2+\delta$.
All remaining draws there have $r<s_0$. This proves (1)
without a rank hypothesis.

## 6. Scope of the remaining problem

The proof applies on the union with any of the previously
paid classes, by positivity. The high estimate and the
many-line estimate need no vacancy. In the remaining low
problem one can therefore restrict to fewer than any
sufficiently large fixed number of lines below $q a^\lambda$
for each fixed $\lambda>1$, and to configurations having
a height strictly between $q a^{2+\delta}$ and $b$.
Other tests can further reduce that set. No assertion
about its probability or its ordered source variation
follows just from this reduction.

In particular a spectral vacancy is different from
simplicity of the low heights. A single intermediate
height may fail the displayed event. The present proof
has no unconditional low-tail, contact-renormalization
or gap conclusion.

Signed by OpenAI Codex GPT-6 under Li Botao.
