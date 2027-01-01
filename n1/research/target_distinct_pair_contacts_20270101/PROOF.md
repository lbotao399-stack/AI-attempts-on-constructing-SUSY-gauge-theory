# Centered marks and row replacement

All cofactor identities refer to the original fermionic orientation. After inserting the gauge weight use just the original scalar vacuum divisor, once. The argument never divides by the unmarked cofactor of a field.

## The path $0\le t\le1$

A slot $i$ is a site, color and chirality. Its two spin entries form a complete pair $e_i$. Distinct slots use disjoint components. Let $P$ be the coordinate projection onto the components of a list $L$ without repetitions. For an operator $D$ with $D^TC=CD$ define
\[
 f(t)={\rm cofactor}_D\!\left(\prod_{i\in L}(e_i-t)\right),\qquad
 M(t)=(I-P)D+P(I-tD).
\]
For $t\ne0$ the [finite Grassmann expansion](TargetDistinctPairContacts/Gaussian.lean) is the oriented Gaussian of $D-t^{-1}P$ times $(-t)^{|L|}$. The charge matrix respects each pair. Squaring the oriented Gaussian gives the determinant, and multiplying the selected rows by $-t$ gives exactly $M(t)$. Its determinant has acquired $(-t)^{2|L|}$. Continuity proves [`square`](TargetDistinctPairContacts/Square.lean), $f(t)^2=\det M(t)$, also at $t=0$. This argument is an identity in the auxiliary variable. It uses no comparison of normalizers.

On a regular field, $D=(I+A)/2$ with $A$ unitary. Suppose $M(t)v=0$ at some real $t<1$. On unselected rows $v_i=-(Av)_i$. On selected rows
\[
 (2-t)v_i=t(Av)_i .
\]
There $|v_i|\le |(Av)_i|$, and equality forces both entries to vanish because $|t|<2-t$. Summing the squares gives equality by unitarity, hence equality on every row. The same vector solves the switched system at **every** parameter. This is [`rigidity`](TargetDistinctPairContacts/Rigidity.lean).

The [real-valuedness and continuity](TargetDistinctPairContacts/Real.lean) of $f$ follow by the finite expansion into raw-pair cofactors and the previously proved sign of the latter. At $t=0$, $f(0)\ge0$. If $f$ became negative by time one, an earlier zero would force the determinant to vanish identically by rigidity, a contradiction. Before time one strict positivity is equivalent to nonvanishing at any one parameter. No such strict endpoint statement is needed. At zero Wilson weight the original density is zero. Everywhere else regularity applies, and positivity passes to the normalized density and its integral under `IsCutoff`.

## Removing only repeated slots

Put $X_i=e_i-1$ and use brackets for the original normalized integral. The single-slot value $m_i=[X_i]$ is nonnegative. A repeated slot satisfies
\[
 X_i^2=-1-2X_i,\qquad [X_i^2]=-1-2m_i\le-1 .
\]
Define $E_{ij}=[X_i X_j]$ for $i\ne j$ and $E_{ii}=0$. This retains the distinct same-site terms. Let $I(x,y)=\tfrac12\sum_{i@x,j@y}E_{ij}$ and $m(x)=\sum_{i@x}m_i$. There are six slots at a site and the shifted raw site insertion is $2\sum_{i@x}X_i$. [`site_pair`](TargetDistinctPairContacts/Sites.lean) gives
\[
 \tfrac18\Re[{\rm massSite}(x)\,{\rm massSite}(y)]
       = I(x,y)-{\bf1}_{x=y}(3+m(x)).
\]
Also $\sum_x m(x)=|b|$, where $b$ is the linear centered mass coefficient. The [full sum](TargetDistinctPairContacts/Total.lean) of $I$ is exactly $|Q|$ by the original contact identity, with the linear correction included. This proof needs no additional guard forcing $b=0$.

For arbitrary field-dependent complex coefficients with almost everywhere bound $|a_{ij}(U)|\le g(x_i,x_j)$, $g\ge0$, take the densities of the same distinct terms, including their common denominator. [`adaptive`](TargetDistinctPairContacts/Adaptive.lean) bounds the integral of the absolute weighted half-sum by $\sum_{x,y}g(x,y)I(x,y)$. Equality holds for $a_{ij}=g(x_i,x_j)$ by [`sharp`](TargetDistinctPairContacts/Sharp.lean). This comparison is for the specified cofactor densities. It gives no independent estimate on a general extra spectator.

## Fixed physical window

Take the soft mask of width $h/13$. It is bounded by the strict hard window of radius $h$ and equals one on the diagonal. By [`deficit_mask`](TargetDistinctPairContacts/Ball.lean) subtracting this soft reading from the full one cancels the entire diagonal subtraction. The [bilinear contact estimates](../target_bilinear_contacts_20270101/README.md) now give $0\le |Q|-q_h\le CS^2/8$ and $|b|\le CS/2$, where $S$ is the recovering-row cost. The scalar inequality $\sqrt{a+b}-\sqrt a\le\sqrt b$ for $a,b\ge0$ gives [`exact_scale`](TargetDistinctPairContacts/Array.lean). In particular $S\le B$, $B\ge1$ and $q_h\le B^2$ give a row price at most $(3+K)B$. The [panel application](TargetDistinctPairContacts/Panel.lean) retains the actual weighted complexity hypothesis and a separation tending to infinity. All constants may depend on the fixed period and window. No shrinking-window uniformity is inferred.
