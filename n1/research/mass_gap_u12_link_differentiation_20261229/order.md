# Which row is hit

Work with the slot order, spin seam, charge matrix $C$, centered source and
exterior product of the original finite regulator. All rows below are on this
same slot set. They may depend on the links. Pairing is bilinear over $\mathbb C$.
Write $D$ for `overlap U` and use
$$
  k(u,v)=(vC)\cdot u,\qquad
  C^T=-C,\qquad C^{-1}=-C.
$$
Let $P(u)$ denote left multiplication by the generator of $u$ and
$A(v)$ left deletion with row $vC$. In [WardExterior](WardExterior.lean)
each kind anticommutes with its own kind, and
$A(v)P(u)+P(u)A(v)=k(u,v)$. These are actual exterior operations, including
the parity converting right removal to left deletion.

## One measured list

For a position $i$, $f_i$ is the **equation row before $D$** and $v_i$
is the ordinary row. The scalar birth $b_{ij}$ is skew. In
[WardLinks](WardLinks.lean) the field holding $b$ is named `n`.
The ordered packet uses
$$
 T_i=-P(v_i)+A(f_i+v_i),\qquad J_{ij}=k(v_i,f_j)+b_{ij}.
$$
Keep all list occurrences. With the head $i$ and tail $l$ the packet is
$$
 B_{i::l}=T_iB_l+\sum_{p=0}^{|l|-1}(-1)^pJ_{i,l_p}B_{l\setminus p},
 \qquad B_\emptyset=1 .
$$
Here the identity operator is meant by $1$. The final observation is
$\epsilon_l B_l x$, with $\epsilon_l=(-1)^{|l|(|l|-1)/2}$. The sign converts
the coefficient convention to the literal ordered observation. The scalar
$c$ is outside this observation. Denote its normalized weighted reading by
$F_l(x,c)$. It includes the original gauge factor and the same vacuum
denominator on every event. See [the native frame](../mass_gap_u12_native_measured_ward_20261229/WardFrame.lean),
[measurement](../mass_gap_u12_native_measured_ward_20261229/WardMeasurement.lean)
and [order](../mass_gap_u12_native_measured_ward_20261229/WardOrder.lean).

## A literal equation

The odd operator at $g$ is
$$
 L_g=P(gD)+A(g-gD)
    =P(gD)-\partial_{g(1-D)(-C)} .
$$
The massless centered equation gives a zero value for $L_g$ at the
front of the whole word on the live gauge collar. The density kills the
complement. The anticommutator with $T_i$ is $k(gD,f_i)+k(g,v_i)$.
Thus the hit for a deletion at position $p$ of $l$ is
$$
 h_p=(-1)^p\{ k(gD,f_{l_p})+k(g,v_{l_p})\}.
$$
Moving the operator through the packet cancels internal scalar-pair terms
in the signed sum. The output sign uses the reversal of both $l$ and the
shortened list. In particular the equation row receives the $D$ and the
ordinary row receives the identity. This ordering follows the algebraic
definitions independently of the informal row names in earlier notes.

For a prefix $Q$ made of $d$ letters, the graded deletion product rule in
[WardMultiplier](WardMultiplier.lean) gives
$$
 (L_gQ)x=L_g(Qx)+(-1)^d Q\,\partial_{g(1-D)(-C)}x .
$$
The second sign is positive before the power $(-1)^d$ because the deletion
inside $L_g$ already has a minus sign. Consequently
$$
 F_l((L_gQ)x,c)=
   \sum_p F_{l\setminus p}(Qx,c h_p)+
   (-1)^d F_l(Q\partial_{g(1-D)(-C)}x,c).
$$
Neither an empty external list nor coincident rows require exceptions.
At an empty prefix the follower can still contribute. An empty follower
has zero deletion.

[WardAdmissible](WardAdmissible.lean) gives closure of the actual covered
test domain under these operations. For the integral form in
[WardLiteral](WardLiteral.lean) the prefix, direction, scalar and each
external coefficient have continuous representatives on gauge support.
The word is in the associated finite span. Each reading has a raw
integrable realization before any cancellation. The equation survives
restriction to a common measurable event and finite refinements by mode
counts, signed index and event bits. The stronger differentiability hypotheses
enter only at the [next stage](mixed.md).
