# A precise two-position exception in a longer word

Keep [Expansion](expansion.md), including the order of the
retained rows. In the ordered list $(P,f_c,g_d)$ put the
weight $h$ on each position of $P$ and weight one on the
two last positions. The subscript on $P$ will be suppressed.
Resolve all these labels independently. With the Hermitian
product linear in its second variable put

$$
  s_{cd}=\langle\xi,Y(f_c,g_d)\rangle/N_*^2,\qquad
  Z(P,f_c,g_d)=Y(P,f_c,g_d)-s_{cd}Y(P).
$$

This is a specified scalar subtraction on the draw. It is
the perpendicular part of the two-argument vector when
$P$ is empty. For general $P$ there is no assertion that
the difference is perpendicular to $Y(P)$ or to $\xi$.

## 1. The exact sign and the shorter lists

Give each position its own formal name. Form a skew array
$b'$ from the direct array $b$ by replacing just
$b_{f_c g_d}$ by $b_{f_c g_d}-s_{cd}$ and making the opposite
change in the transposed entry. Keep all other entries,
including those to $B$, fixed. Take the Pfaffian on each
sublist, using that same array $b'$. It agrees with the
original when one of the two designated positions is absent.
On the full list it gives exactly $Z$. Indeed the positions
are adjacent in the displayed order. Pairing them has sign
$+1$ and deleting them leaves the old order of $P$ followed
by the spectators. Multilinearity in this one skew entry proves
the formula even if the two row values coincide. For a different
order first perform the permutation, keeping the sign on the
whole identity.

[Last](Last.lean) and [Subtract](Subtract.lean) prove this
directly from [Expansion (1)](expansion.md) with no assumption
that the modified array comes from a covariance. In the recursion
the two cross terms with a partner among $f_c,g_d$ have
unchanged shorter lists. Every other term has both terminal
positions, with the minus term carrying exactly the recursion
of $Y(P)$. [Terminal](Terminal.lean) identifies the resulting
weighted sum over the full list with the iterated sum over
$P,c,d$. In particular all phases can depend jointly on the
labels once the two vectors are subtracted at each tuple.

## 2. The two unrestricted sums

[Filtered (3)–(5)](../mass_gap_u08_filtered_exterior_rows_20261229/filtered.md)
gives the following inequality on the actual retained vector.

$$
    N_*\|Z(f_c,g_d)\|\le\|Y(f_c)\|\,\|Y(g_d)\| .                    \tag{1}
$$

To see which scalar appears, write $Y(f_c,g_d)=A v+b\xi$
in the relative creation representation there. Then
$A^*\xi=0$, $\|A\xi\|=\|Y(f_c)\|$, $\|v\|=\|Y(g_d)\|$
and $\|A w\|^2+\|A^* w\|^2=\lambda\|w\|^2$ for all $w$.
Taking the inner product with $\xi$ gives $b=s_{cd}$.
Evaluating first at $\xi$ and then at $v$ proves (1).
The scalar includes the relative creation correction in
addition to the direct entry. See [Parallel](Parallel.lean).

Take $X_j,T_0$ as in [Expansion (5)](expansion.md).
Summing (1) gives
$\sum_{c,d}\|Z(f_c,g_d)\|\le X_f X_g/N_*\le T_0/m$.
Each one-position sum costs at most
$\sqrt{N_* T_0/m}\le N_*+T_0/m=:M$. This includes the
positions of $P$. For a two-position sublist starting with
a paid position use [Expansion (3)](expansion.md) to get
$At(M+N_*)\le 2 A^2 M$. Thus the empty, singleton and pair
bounds for the modified array all hold with

$$
         Q_j=j! A^j t^{\lfloor (j-1)_+/2\rfloor} M .
$$

Any longer sublist starts with a paid position. Its row of
$b'$ is unchanged. The induction step now follows from
$At(Q_{j+1}+(j+1)Q_j)\le Q_{j+2}$ for $j\ge1$, by the same
factorial and power comparison as in Expansion. With $s=|P|$
this proves

$$
 \sum_{\mathbf c_P}\prod_{i\in P}h(c_i)
       \sum_{c,d}\|Y(P,f_c,g_d)-s_{cd}Y(P)\|
      \le (s+2)! A^{s+2} t^{\lceil s/2\rceil}(N_*+T_0/m).        \tag{2}
$$

See [Two](Two.lean), [Second](Second.lean), [Twice](Twice.lean),
[Reduced](Reduced.lean) and [Residual](Residual.lean).
Use a factor one for a product on the empty set. There is
only one $T_0/m$ in (2), so [Linear](Linear.lean) and
[Transfer](transfer.md) give the claimed absolute **first**
moment, also with a fixed contact. This argument does not
square that factor under the integral.

## 3. A variant using the positive profile

For comparison with the U13 work, set
$K_A=K-K B^\dagger(I+B K B^\dagger)^{-1} B K$.
The inverse exists by accretivity. Under the actual profile
hypotheses of the
[positive profile calculation](../mass_gap_actual_normalized_partition_regular_massive_and_axial_source_20261230/U13/U13-1716-actual-parallel-scalar-positive-retained-profile-dressed-covariance-dec30.md)
and the
[mixed-row bound (1)](../mass_gap_actual_one_vacuum_joint_rare_history_and_odd_response_20261230/U13/U13-1716-actual-parallel-scalar-exact-distinct-height-H-insertion-reduction-dec30.md),
one can **also** subtract
$s^A_{cd}= f_c K_A J g_d^T$ in (2), at a fixed factor.
Indeed those identities give

$$
       N_*\sum_{c,d}|s_{cd}-s^A_{cd}|
          \le\sqrt2\, X_f X_g/N_* \le \sqrt2\, T_0/m.
$$

Multiply by the all-paid bound for $P$ in Expansion (4)
divided by $N_*$. The additional cost is at most
$\sqrt2\,s! A^s t^{\lceil s/2\rceil} T_0/m$.
The same comparison and exceptional-draw estimates apply
since $\|(I+BKB^\dagger)^{-1}\|\le1$. This corollary uses
the two linked written results. The Lean estimate (2)
uses only the intrinsic subtraction.

The actual full array contains the subtracted multiple.
There is no summability conclusion here for that multiple
without further weights or structure. The calculation does
not insert a profile into the physical sea or change the
observable.
