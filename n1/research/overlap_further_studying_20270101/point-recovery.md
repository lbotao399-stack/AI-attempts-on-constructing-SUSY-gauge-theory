# Recovering a local insertion in operator norm between heat factors

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Assume [Low words](low-words.md) and
the analytic hypotheses of [Energy norm, Theorem 1 and (6)](../overlap_adjoint_20261205/overlap_schedule_expansion_operators_dec27.md).
In particular we use the **operator** estimate for a cluster of
smooth fields with a time extent. The norm of a single vector on
the vacuum would not suffice in the middle of a product.

## 1. A uniform bound on each fixed dimension space

Use the full row matrix $C_w$ and fixed physical row coordinates
$B_w$ of [Lift ranks §1](lift-ranks.md). For any vector $v$ of
these measured coordinates define the centered insertion
\[
    Y_{w,l}(v;z)=\sum_j (C_w^\dagger v)_j
                  (X_{l,j}(z)-\omega(X_{l,j}(z))\,1).
\]
Write $V=B_w^{-1}v$ and denote its point field at $z$ by $V(z)$.
The inverse of $B_w$ is **not** used in the prescription for $Y$.
Then for some finite $K_w$, at $M^{-1/6}\le t\le1$ and $z=0$,
\[
 \boxed{\quad
     \|e^{-tH}(Y_{w,l}(v;0)-V(0))e^{-tH}\|
                  \le C_w t^{-K_w} M^{-0.95}|v| .
       \quad}                                                       \tag{1}
\]
On the left we mean the Euclidean insertion operator of Energy
norm (2), also for the cluster which need not be on a time
slice. Constants may depend on all profiles and on $w$. Increasing
the lower endpoint by a fixed factor is harmless for any fixed
choice of shapes. The result concerns the selected physical
theory at large interior levels, not a finite-spacing evolution
operator.

Here is a way to avoid losing a small power for **each** letter in
a long spanning word. Fix one column with $k$ low fields. Take a
larger auxiliary order $v_*=w+m$ for an integer $m>1+0.02k$.
There is no enlargement of the data in $C_w$. Work temporarily
in the fixed coordinates through $v_*$, with a common reference
for this finite list. Expand each input from thin to fixed fields.
By [Ring (5)](../overlap_adjoint_20261205/overlap_chiral_ring_relation_dec27.md)
on the unnormalized profiles, an entry of total dimension $u$
including derivatives has coefficient at most $C M^{-u+0.02}$
on a unit-mass rescaled profile, with the field derivatives
included in $u$. Equivalently move the derivatives to the shape
and increase the power of $M$ correspondingly. Apply Energy norm
(3) at order $v_*$ and radius $1/M$ to each term, with exponent
loss $0.01$. It gives a centered coefficient $D_*$ with remainder
at most
\[
    C t^{-K} M^{-v_*-1+0.01+0.02k}
                    \le C t^{-K} M^{-w-1}.                           \tag{2}
\]
Use that same coefficient on fixed exterior rows by
[Expansion (2)](../overlap_adjoint_20261205/overlap_schedule_expansion_dec27.md).
For that use the bound in (2) holds without the heat factor.

Independently, the normalized thin expansion of Expansion (3)
applies at order $v_*$ to this **whole column**, whether or not
it is part of a spanning family at the higher order. It gives
a bounded normalized vector, hence a coefficient
$\widetilde D_*=M^{-4}I_l A_{l,*}$ with error $O(M^{-v_*-0.97})$
on fixed integrated rows as in Low words §3. Use an output
profile with enough zero moments for this larger order. In
particular by Ring (5) each component of $\widetilde D_*$ of
total dimension $u$ is bounded by $C M^{-u+0.02}$ before
projecting to fixed physical coordinates. Passing to an adapted
physical basis preserves these upper bounds, since a component
can then only move to the same or a lower dimension. Use fixed
representatives at the larger order, projecting along the
moving equations **before** multiplying by $M^{-4}I_l$.
The projections have bounded norm there. Any change to a common
reference is fixed and filtered.

Test $D_*-\widetilde D_*$ on a separating list through $v_*$.
It is $O(M^{-w-1})$ by (2) and the preceding estimate.
Consequently the components of $D_*$ strictly above $w$ are
$O(M^{-w-0.98})$, since dimensions in one parity differ by at
least one. Drop them. The remaining vector differs from the
column $D_l$ of Low words through $w$ by at most
$C M^{-w-0.97}$ by testing again through $w$. Each discarded
component and the difference on the lower space cost at most
a fixed power of $1/t$ per unit coefficient by Energy norm (6).
Thus the centered word minus $D_l(0)$ costs at most
$C t^{-K} M^{-w-0.97}$. This proof used neither an exponent
loss uniform in $k$ in the fixed-field estimate nor a bound on
the conditioning of an infinite family of probes.

Finally $\|C_w^\dagger\|\le C M^{w+0.02}$ and
$B_w D_l C_w^\dagger=1+O(M^{-0.95})$ by (2) of Low words. Apply
the last estimate on point fields again. This proves (1), also
for bounded varying input vectors. The same proof works after
a finite set of fixed rotations of the whole cluster about its
center, with the corresponding rotation of $V$. To see this
with the **same** coefficients in $Y$, rotate the point
expansion of each column by covariance. Its coefficient is
identified with that of the rotated Energy norm expansion to
the accuracy in (2) by fixed separating rows. The heat norm
itself is taken in the new placement. No bounded Euclidean
rotation operator on the reconstructed Hilbert space is needed.

## 2. Multiplying recovered fields

Use a fixed finite number of centers separated by at least
$R$ in Euclidean time with $R\le1$. Put the exterior tests
at fixed positive time distance from this group, on either
side. Allow a smooth common translation of the center group
over a fixed compact interval preserving the margins. For
$M^{-1/6}\le R/4$, replacing the point fields by the $Y$'s
in an ordered correlation costs at most
\[
                         C R^{-K'} M^{-0.95}                         \tag{3}
\]
on bounded input vectors. This includes replacing each input
coordinate by one in error $O(M^{-0.95})$. Indeed assign heat
margins $R/4$ on either side of every cluster. The remaining
heat factors are contractions. The represented product equals
the separated correlation by translation and composition of
the insertions on the positive-time word space. With points,
approximate by smooth profiles and use the point heat bound
and the limiting insertion identity. Apply (1) to the one
changed factor in a telescope and bound the rest by (1)
and Energy norm (6). The fixed exterior gives two vectors of
bounded norm. The same proof works for a scalar product
subtracted by multiplying a vacuum number and an exterior
expectation.

One may take $R=1/\log M$ to suppress this error relative to
**every** fixed power of $R$. Alternatively for specified $K'$
and desired power $b$ take $R=M^{-\alpha}$ with
$0<\alpha<\min(1/6,0.95/(K'+b))$. These sequences need no
control of a simultaneous spacing and distance limit. At any
one $M$, all distances are fixed positive physical numbers
when taking the two regulator limits.
