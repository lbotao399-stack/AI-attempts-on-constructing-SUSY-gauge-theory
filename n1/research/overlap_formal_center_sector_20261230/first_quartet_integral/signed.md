# A signed test at the first restored quartet

Use the conventions of F/sources (16), (20), A/occupied words (1)–(3)
and L/words §1. The two main sources are
$$
 \begin{aligned}
 A&=\texttt{n1/research/overlap\_adjoint\_20261205},\\
 F&=\texttt{n1/research/overlap\_d11\_nonexact\_center\_flux\_20261226}
 \end{aligned}
$$
at `2132234d97c878a75827fbc268fe8642d228f42d`.
A/occupied words and A/division square abbreviate
`overlap_occupied_words_dec24.md` and `overlap_division_square_dec24.md`.
L is `n1/research/overlap_formal_center_sector_20261230/low_list`
at `74586ba7cadf0ff1af43efab241b58d87b858a72`.
Use L/projection (1)–(2) and L/lists §2 on the fixed physical side
$d=aN$ with $\beta\asymp\log N$. Keep equal even sides, all four AP
spin cuts, one massless Majorana half-overlap, the original SU(2)
gauge weight with closed $B$ and its undivided insertions normalized by
$z_h=\int c_h\,d\mu_B>0$. The parity $h$ is zero or one,
$c_h=[m^h]\mathrm{Pf}(C[D+m(1-D)])$ and $s=\dim_{\mathbb C}\ker D/2$
satisfies $s=h\bmod2$. Put $r=h+2$. We use only ordinary rows
$f_i=a^2\phi_i(ax)^T\otimes h_{I,p}(x)^T$ of the prescribed clover or
polar types with unit $C^1$ compact profiles in the fixed lift.
Every source slot has the additional factor $\sqrt a$.

## Quantities and conclusion

Let $T_{j,W}$ be the source-order **centered** coefficient on $2j$
such rows, using the zero modes and all mixed heights in $W$. Take
$W=L_0=(0,w]$ or $W=F_0=(0,1)$ with $w=a\beta^{-1/40}$. Thus
$T_{j,F_0}$ is precisely the ordinary centered word of A/occupied
words (2). In $T_{j,L_0}$ sum all allowed heights **before** taking
absolute values, retaining the signs. Equivalently restrict every row
to the corresponding spectral subspace including the kernel. The
spectral projection commutes with chirality and the antiunitary.

For $j$ single-chirality rows $f_i$ of signs $\chi_i=\pm1$, define
$$
 P_{j,W}(f_1,\ldots,f_j)=\left(\prod_i\chi_i\right)
    T_{j,W}(f_1,f_1^\natural,\ldots,f_j,f_j^\natural),
 \qquad f^\natural=\bar f J_{\rm spin}.
$$
The partners are themselves physical tags. We keep the same source
order within each pair. Field order multiplies a $2j$-slot
coefficient by $(-1)^j$. In particular the positive sign convention
for $P$ agrees with A/division square (1). Its fixed-link proof applies
to these projected rows even at rank changes. Put
$$
 b_{j,W}=\sup_{f_1,\ldots,f_j}\frac1{z_h}\int P_{j,W}\,d\mu_B,\qquad
 t_{j,W}=\sup_{f_1,\ldots,f_{2j}}\frac1{z_h}\int |T_{j,W}|\,d\mu_B .
$$
The suprema are over physical tests chosen independently of the
integration variable, and general spin is allowed in $t$. Constants
are uniform in profile choices and dictionary size. With
$\rho^2=(1+\log\beta)/\lfloor\beta^{1/12}\rfloor$, $\lambda=a\rho^2$,
$\delta=(1+\log\beta)\beta^{-7/120}$, we obtain
$$
 \begin{aligned}
 b_{r,W}&\le t_{r,W}\le C b_{r,W},\\
 b_{h,W}&\le t_{h,W}\le C_d\lambda^h,\qquad
 t_{h+1,W}\le C_d\lambda^{h/2}\sqrt{b_{r,W}},                       \tag{S1}\\
 \left|\sqrt{b_{r,L_0}}-\sqrt{b_{r,F_0}}\right|
        &\le C_d\lambda^{h/2}\delta.                               \tag{S2}
 \end{aligned}
$$
In fact (S2) holds for the $L^2(d\mu_B/z_h)$ norm of the difference
of the two fieldwise square roots for each fixed paired test.
For each such test this is a genuine absolute estimate in the
specified sector's own units. The first line of (S1) holds also
when $|\int T|$ replaces $\int|T|$ in $t$. Only $r$ complete
physical pairs are needed. There is no sum over a site frame, no
test at degree $2h+8$ and no fieldwise division by a vacuum.

## Proof at fixed links

Use the paired polar form of A/occupied words 92–148. Write
$p_*=\prod_{\sigma_i>0}\sigma_i$ with one singular value per skew
pair. On $s=h$ we have $p_*=c_h$. For kernel chirality $\chi$ the
source factor is the compulsory top product on its pairs, with sign
$\chi$ per pair. Each mixed block with height $0<c<1$ contributes
the empty factor $c^2$ and relative cross matrix $\kappa_c J$,
$\kappa_c=\sqrt{1-c^2}/c$, $J_{12}=1=-J_{21}$. The four-slot
coefficient relative to that empty factor is $-\kappa_c^2$.
These relative contractions are used on positive blocks only.
A coefficient at $j$ uses all kernel slots and $j-s$ cross
contractions. Thus for $j=r$ it uses $s=h+2$ or $s=h$.

On $s=h+2$, only the kernel contributes. Split the rows by chirality.
Their counts must equal the complex kernel dimensions $2s_\chi$.
Stack each row with its partner on the $s_\chi$ paired kernel lines,
forming a matrix $U_\chi$. For a matrix of paired quaternionic
columns and rows write
$\Delta(U)=\sqrt{\det_{\mathbb C}(U^\dagger U)}$.
The absolute determinant of the original rows on those columns is
at most $\Delta(U_\chi)$ by complex Cauchy–Binet. The latter equals
the sum of the nonnegative complex determinants selecting
$s_\chi$ **complete** row pairs. This is quaternionic Cauchy–Binet,
obtained by expanding the Pfaffian of the paired Gram matrix as in
L/words (R1). Multiply the two bounds by $a^r p_*$ to get a sum
of the $P_{r,W}$ on subsets of the original tags.

On $s=h$, take $A$ to be the chirality $\chi$ of the kernel if
$h=1$, and plus if $h=0$. Use $B'$ for the opposite chirality.
The necessary row counts are $2h+2$ on $A$ and two on $B'$.
Order the $A$ rows first, remembering the permutation sign. Stack
these $A$ rows with their partners. Write $U$ for the resulting
matrix on the $h$ kernel pairs and $F$ for the same stack on the
positive mixed lines on side $A$. The two original $B'$ rows have
mixed coordinates $g_1,g_2$. Put
$$
 v_j(W)=F\left(\bigoplus_c\mathbf1_W(c)\kappa_c J\right)g_j^T .
$$
These are columns on the stacked row space. The signed coefficient
on the original $A$ rows and both $B'$ rows is
$$
 -\chi^h a^r c_h\,\det_{\mathbb C}[U,v_1,v_2]_{\rm original}.
                                                                    \tag{S3}
$$
Indeed the two cross contractions on the last two rows give the
negative of a two-by-two determinant. The remaining kernel exterior
top gives the other columns with sign $\chi^h$. Interchanging which
chirality is first preserves the cross matrix, since $-J^T=J$.

If $U$ has deficient rank all such minors vanish. Otherwise let
$Q_U$ project orthogonally off its columns, using the identity when
$h=0$. Complex Cauchy–Binet and then the area bound for the last
two columns give
$$
 \left|\det[U,v_1,v_2]_{\rm original}\right|
 \le \Delta(U)\|Q_U v_1\|\,\|Q_U v_2\|
 \le \tfrac12\sum_{j=1}^2\Delta(U)\|Q_U v_j\|^2 .
$$
Appending the partner of $g_j$ appends the paired column to $v_j$.
The two projected columns are orthogonal with equal norms since the
column space of $U$ is paired. Thus $\Delta(U)\|Q_U v_j\|^2$ is
the paired Gram volume on $[U,v_j,\text{partner of }v_j]$.
Quaternionic Cauchy–Binet sums it over $h+1$ complete $A$ row
pairs. Multiplying by $a^r c_h$ gives exactly the sum of
$P_{r,W}$ on these pairs and $g_j$ with its partner, since
$\chi^{h+1}(-\chi)=-\chi^h$. This proves the first line of (S1).
There are at most finitely many choices depending only on $r\le3$,
even after splitting general spin and summing the strata by
positivity. Each resulting pair test uses one original tag and
its own partner. No superposition across different clover planes
is needed.

For $j=h$ only the kernel top is possible, or the empty value
if $h=0$. L/projection (1)–(2) gives $C_d\lambda^h$ in the
integrated norm. For $j=h+1$ apply A/division square (1) to
the projected rows with their $\sqrt a$ factors. A nonzero term
on the right must split $2h+2$ labels between two paired words
of counts at least $h$ and of parity $h$. Consequently the counts
are $h,h+2$ in one order. Apply Cauchy–Schwarz in $d\mu_B/z_h$.
This proves the rest of (S1) with either filter.

## Removing the filter in the paired test

At $s=h+2$ the paired test does not change. For $s=h$ on a
nonvanishing assignment use just the $h+1$ paired $A$ rows of
the test, and one $B'$ row with its partner. The formula above
now reads exactly
$$
 P_{r,W}=a^r c_h\,\Delta(U)\|Q_U v(W)\|^2 .
$$
On the good set of L/projection we have
$\sqrt{\Delta(U)}\le C_d\rho^h$ and
$$
 a\|v(F_0)-v(L_0)\|\le C_d(a\rho^2/w+a/t)\le C_d\delta,
 \qquad t=\beta^{-1/10}.
$$
For the first interval $(w,t]$ use $\kappa_c\le1/w$ and
$\|\Pi_t\bar f^T\|\le C_d\rho$ on both rows. Above $t$ use the
full row norms and $1/t$. The reverse triangle inequality gives
$$
 \left|\sqrt{P_{r,F_0}}-\sqrt{P_{r,L_0}}\right|
       \le C_d\lambda^{h/2}\delta\,\sqrt{c_h}.
$$
On the bad set use full row norms $C_d\sqrt\beta$ and the bound
$a\|v(F_0)-v(L_0)\|\le C_d a\beta/w$.
The integrated square error there is negligible by
L/projection (1), since $c_h\le \beta^h C(\beta^{-1})$ for
the constant floor of that estimate. Taking the norm and the
supremum proves (S2). In particular
$$
 t_{r,L_0}\ \le\ C_d\left(b_{r,F_0}+\lambda^h\delta^2\right),
 \qquad
 b_{r,F_0}\ \le\ 2t_{r,L_0}+C_d\lambda^h\delta^2 .
$$
One can also subtract (S3) at the two filters before taking
absolute values. Expand the difference in the last two columns,
using one high-column difference and one unchanged column in each
term. Apply the same projected area bound, (S2) in its fieldwise
difference-column proof and Cauchy–Schwarz. This yields
$$
 \sup_f\frac1{z_h}\int |T_{r,F_0}-T_{r,L_0}|\,d\mu_B
 \le C_d\lambda^{h/2}\delta\,
       (\sqrt{b_{r,F_0}}+\sqrt{b_{r,L_0}}).
$$

## Scope for the original ordinary polynomial

On the event $n(w)=\#\{i:\sigma_i\le w\}\le h+2$, at this
degree there is at most one possible all-low skew list. Thus
for that event the signed low estimate also controls the variation
of the original ordinary low coefficient after restoring its
diagonal quadratic below. On arbitrary fields it controls the
absolute value of the sum, with no assertion on the variation
between different lists.

For the ordinary coefficient $O_{r,W}$ of F (16), the difference
from the centered coefficient comes only from multiplying by the
ordinary same-chirality quadratic exponential of A/occupied words
(2) on the selected positive bands. Include the units in $F_0$
for this exponential. On the kernel its extra terms vanish against
the compulsory top. Each quadratic entry costs $C_d\lambda$ on
the low band and $C_d a$ on the full band on the same good set.
On the bad set fixed-degree coefficients are negligible. Indeed
their absolute values are bounded by a fixed polynomial in $\beta$
times $C(\beta^{-1})$, by the paired determinant bound of
L/lists §2 and the same diagonal factor removal. Thus with
$q_{L_0}=\lambda$, $q_{F_0}=a$ we have
$$
 \sup_f z_h^{-1}\int |O_{r,W}-T_{r,W}|\,d\mu_B
 \le C_d(q_W\lambda^{h/2}\sqrt{b_{r,W}}+q_W^2\lambda^h)
       +e^{-c_d V\rho^2}.
$$
Using positivity for the paired centered test to bound $b_{r,W}$
in the reverse direction and absorbing the square-root term,
boundedness or convergence to zero of $b_{r,F_0}$ is therefore
equivalent to the respective property for the supremum of either
$|\int O_{r,L_0}\,d\mu_B|/z_h$ or $\int|O_{r,L_0}|\,d\mu_B/z_h$.
This concerns physical ordinary sources only. A fixed total radius
tag sum at this degree costs at most $R^{2r}/(2r)!$ times the
coefficient supremum. No estimate uses a quotient by $c_h(U)$.
There is no estimate here of $b_{r,F_0}$ itself, of the unknown
restored scalar expectation, or of the unbounded range of ranks.
No equality of flux weights or exchange of limits is involved.

For example, as a paired-coordinate diagnostic at $h=0$ use
two unequal positive $\kappa_1,\kappa_2$ and paired block rows
$(1,1)$ and $(\kappa_2,-\kappa_1)$, with each scalar multiplying
the two-by-two identity. Both heights may be below $w$.
The signed centered mixed word is proportional to
$(\kappa_1\kappa_2-\kappa_2\kappa_1)^2=0$. Its three separate
height lists have nonzero coefficients of relative magnitudes
$1,2,1$. This illustrates the scope of the estimate in spectral
coordinates and makes no assertion of realization by any physical tag.
