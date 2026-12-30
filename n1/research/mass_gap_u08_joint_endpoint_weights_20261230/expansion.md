# An absolute sum over independent endpoint heights

Use the conventions of [the statement](README.md). This part
is finite dimensional. Work on a single draw with $0<m<1$.
Set $D_m=D+m(1-D)$ and $K=(1-D)D_m^{-1}$. Let $J=C^{-1}$
be the unitary charge matrix of the fine covariance. Let $B$
be the full uncut retained block, with $D_0$ complex rows.
Use the genuine pairing and both Weyl types. We first work
with unscaled centered entries. The physical centered factors
and raw contacts are treated in [Transfer](transfer.md).

## 1. Ordered exterior coefficients

The empty vector $\xi$ has the coefficients of the skew
exponential with covariance $M=B K J B^T$ in the source order.
In particular $\xi_\varnothing=1$ and $N_*=\|\xi\|\ge1$.
For any ordered list of row arguments $P$, put $Y(P)_I$ equal
to the Pfaffian of the skew covariance on $P$ followed by
$B_I$ in increasing order. Odd lengths give zero. No division
by a retained Pfaffian occurs. The fine Pfaffian is already
in the law.

For a row $f$, use the whole projection $E_c$ and let
$f_c=fE_c$. If $a$ denotes a labeled row, write
$u_a=a K J B^T$ and $b_{ae}=a K J e^T$. Let $\Gamma$
multiply an exterior coefficient of degree $j$ by $(-1)^j$,
and $C_a v=u_a\wedge\Gamma v$. The following recursion is exact.

$$
 Y(a,P)= C_aY(P)+
  \sum_{i=1}^{|P|}(-1)^{i-1} b_{aP_i}Y(P\setminus i).              \tag{1}
$$

Indeed an external partner at position $1+i$ has sign
$(-1)^{i-1}$. For a partner at the $j$th occupied retained
slot, the sign is $(-1)^{|P|+j-1}$. The wedge carries
$(-1)^{j-1}$ and the degree of each nonzero coefficient of
$Y(P)$ equals $|P|$ modulo two. This proves the second sign.
The operator norm of $C_a$ is at most $\|u_a\|$ by the
orthogonal split along the span of $u_a$ and its complement,
also if $u_a=0$. Exchanging two displayed positions negates
the Pfaffian. Their norms are symmetric even for repeated rows.

We use [Expand](Expand.lean) for the recursion as a finite
hypothesis. [Lift](Lift.lean), [Tuple](Tuple.lean) and
[Exchange](Exchange.lean) prove the independent product sum
over the positions and its invariance under relabeling. Labels
of the *positions* can always be kept distinct, including
when the actual input rows coincide. In particular a designated
position can be last.

## 2. One paid position

Use a common bound $R$ on the norms of all displayed rows,
after any comparison made in [Transfer](transfer.md). For
now let the weight $w_i(c)$ of a position lie in $[0,1]$.
Call position $i$ paid if

$$
 \begin{aligned}
 \sum_c w_i(c)\|u_{f_{i,c}}\|&\le At,\\
 \sum_{c,d}w_i(c)w_j(d)|b_{f_{i,c},f_{j,d}}|&\le At\qquad
                   \text{for every partner }j .                    \tag{2}
 \end{aligned}
$$

Here $A\ge1$ and $0\le t\le1$. When $w_i\le h$,
$h(c)=\min(1,c/r)$, the second bound holds with $R^2/r$
on the right. Indeed $JE_d^T=E_d J$, $K$ commutes with all
$E_c$, and $c\|K E_c\|\le1$ by
[Source (3)](../mass_gap_d01_vanishing_sea_mass_20261229/source.md).
Only $c=d$ survives. Cauchy–Schwarz on the lengths and
Parseval give the claim. At zero the paid weight is zero.

Put $H=\sum_c h(c) E_c$ and $X=B K J H^T$. Since
$u_{f_c}^T=-B K J f_c^T$, the first bound holds with
$R\|X\|_{\rm HS}$ on the right. To check this, normalize the
nonzero $f_c^T$. They are orthogonal. The sum of squared
norms of their images through $X$ is at most
$\|X\|_{\rm HS}^2$. Use Cauchy–Schwarz with the lengths of
the rows. Zero columns contribute zero. See
[Column](Column.lean). The same matrix works for all paid
positions. None of this imposes the displayed row bound $R$
on the uncut block $B$.

## 3. Factorial bound and the missing weight

Set $V(P)=\sum_{\mathbf c}\prod_i w_i(c_i)\|Y(P_{\mathbf c})\|$
and $V(\varnothing)=N_*$. In (1) the norm of every summand
left after a contraction is independent of the two labels
removed. Thus for a paid first position,

$$
 V(a,P)\le At\left(V(P)+\sum_{i=1}^{|P|} V(P\setminus i)\right).
                                                                    \tag{3}
$$

The sum counts positions, with multiplicity. Equation (3)
follows from [Pairs](Pairs.lean) and [Create](Create.lean).
For $k$ displayed arguments it gives

$$
 \begin{array}{ll}
 V(P)\le k! A^k t^{\lceil k/2\rceil} N_* &
       \text{if all are paid},\\
 V(P)\le k! A^k t^{\lfloor k/2\rfloor}(N_*+X_j) &
       \text{if all except a last position }j\text{ are paid}.
 \end{array}                                                       \tag{4}
$$

Here $X_j=\sum_c\|Y(f_{j,c})\|$ uses no weights.
For a singleton use (2) or $X_j$ as applicable. Every
sublist inherits the condition on all positions except possibly
the last. For length $k\ge2$, the one-deletion term in (3)
pays $(k-1)!$ and the two-deletion terms pay $(k-1)(k-2)!$.
Their sum is at most $k!$. The two decreases in length cost
one factor $t$ and at most two factors $A$ in the target.
For each rounding in (4), one plus the exponent after removal
is at least the exponent before removal. This also covers
$t=0$. See [Bound](Bound.lean), [Decay](Decay.lean) and
[Lists](Lists.lean).

Let $O$ be the positive odd complete-line sum in vacuum units.
The first-column estimate of
[Columns (4)–(5)](../mass_gap_u08_filtered_exterior_rows_20261229/columns.md)
is

$$
        m X_j^2 \le N_* T_0,\qquad T_0=2D_0 R^2 O .                  \tag{5}
$$

It uses $K+K^\dagger=2mKK^\dagger$ and the split of the
uncut vector by its two chiral charge classes, through the
wedge columns of $\xi$. These are the hypotheses of
[Source](Source.lean) and [Loose](Loose.lean). They do not
involve the two-endpoint scalar.

If a multiplier is bounded by a sum of $M$ products as in
(4), use the common pointwise bound $\sqrt{N_* T_0/m}$
for every $X_j$. Thus, with $W$ bounding the sum of the
prefactors in (4), including any fixed constants in the
multiplier, the grouped value $V$ satisfies

$$
  V\le W (N_*+\sqrt{N_*T_0/m}),\qquad
  m V^2/N_*\le 2W^2(mN_*+T_0).                                      \tag{6}
$$

The triangle inequality works before any grouping, for joint
tests depending on the history or all labels, with contractions
on the output that can vary at each tuple. See
[Joint](Joint.lean), [Maximum](Maximum.lean),
[Families](Families.lean) and [Cost](Cost.lean).
Changing the phases of Wick matchings separately within a
tuple would change (1) and is outside this result.
