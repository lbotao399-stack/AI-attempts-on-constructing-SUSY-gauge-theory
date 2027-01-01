# An actual primitive for the chiral square at fixed separation

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Assume the hypotheses of [Charge on a source](charge-source.md),
[Ring](../overlap_adjoint_20261205/overlap_chiral_ring_relation_dec27.md)
and [Operator expansion](../overlap_adjoint_20261205/overlap_schedule_expansion_operators_dec27.md)
on the same selected overlap theory. Independent review pending.

Work with $q=\bar{\mathsf Q}_-$ and denote its closed charge by $Q$.
For forms write $\delta_Q$ for the graded commutator, with $Q^*$
on the bra when moving the left action. Use the norm
\[
       \|A\|_{-l}=\|(1+H)^{-l}A(1+H)^{-l}\|.
\]
We give an exact charge equation at each sufficiently small spatial
separation, with a controlled nonlocal part of its primitive. A
limiting assertion that a sequence of variations tends to the
desired vector would only give membership in the closure of the
range.

## 1. The spatial result

Write $P_r(v)=\varphi(rv)\varphi(0)$, for a spatial unit vector
$v$, on the time-zero plane. There is an odd centered local field
$Y_R(v)$ through dimension $11/2$ and an odd form $K_R(v)$ such that
\[
 \boxed{\qquad
 P_R(v)-\xi\,1=\delta_Q\big(Y_R(v)(0)+K_R(v)\big).
 \qquad}                                                             \tag{1}
\]
For each $0<\epsilon<1/2$, some fixed finite $l$ and small $R>0$,
\[
          |Y_R(v)|\le C R^{-3-\epsilon},\qquad
          \|K_R(v)\|_{-l}+\|\delta_Q K_R(v)\|_{-l}
                               \le C R^{1-\epsilon}.                 \tag{2}
\]
Use the same $l$ at all these separations. The first norm is in a
fixed finite-dimensional local field space. Formula (1) holds on
smooth energy vectors as a form identity and beside arbitrary
separated Euclidean fields away from the small ball. $K_R$ is
constructed with insertions on the segment $[0,Rv]$ and local
subtractions at its endpoint $0$. No affiliation of the resulting
form with a von Neumann algebra is asserted.

### Removing the angular average

We first work in Euclidean space. Let $u\in S^3$, and use
[Expansion (2)](../overlap_adjoint_20261205/overlap_schedule_expansion_dec27.md)
through dimension six. Denote the centered coefficient of $P_r(u)$
by $A_r(u)$. Its number is $\xi$. Use the continuous choice of
coefficients or an equivalent choice by fixed finite detectors.
Let $D_\mu$ be the four descending fields of (2) of the source
note, and write
\[
          B_{\mu,r}(u)=D_\mu(ru)\varphi(0).
\]
It has zero vacuum value by parity. Let $b_{\mu,r}(u)$ be its
coefficient through dimension $11/2$. The dimension sum is $13/2$.
Thus
\[
 B_{\mu,r}(u)-b_{\mu,r}(u)(0)=O(r^{-\epsilon}),\qquad
                  |b_{\mu,r}(u)|\le C r^{-3-\epsilon} .              \tag{3}
\]
The first error is tested on separated exterior words, also with
their variations. All constants are uniform in $u$. The second
estimate uses the lowest odd dimension $7/2$.

For a unit sphere path from $u'$ to $u$ of length at most $\pi$,
the derivative of $P_r$ on the path is the $q$ variation of
$r\dot u_\mu B_{\mu,r}$. Consequently in the fixed local quotient
\[
 A_r(u)-A_r(u')
       =q\int_{\rm path} r\,b_{\mu,r}(w)\,dw_\mu
                                      + O(r^{1-\epsilon}).            \tag{4}
\]
Indeed test the endpoints by a fixed separating family through
dimension six. Move $q$ onto these tests before using (3), and
back onto the local field afterward. This needs no derivative
of an expansion error. Use measurable shorter arcs, choosing one
at the antipode, and integrate over $u'$ with unit mass.

By Ring Theorems 1(b) and 2 the averaged coefficient is within
$O(r^{1-\epsilon})$ of $q$ of a centered field through $11/2$.
Here uniqueness in the finite local quotient is applied to the
averaged expansion and Ring (3). With
$\mathcal I=q\mathcal Q_{11/2}\subset\mathcal Q_6$ we obtain
\[
       \operatorname{dist}\big(A_r(u),\mathcal I\big)
                         \le C r^{1-\epsilon}.                        \tag{5}
\]
This step uses all four directions of descent for **one** $q$.
A spherical statement alone does not give a time-zero form estimate.

### The integral toward zero

For fixed $v$ put $B_r=\sum_\mu v_\mu B_{\mu,r}(v)$ and use the
corresponding $b_r$. Define
\[
 K_R=\int_0^R\big(B_r-b_r(0)\big)\,dr,\qquad
           T_s^R=A_s(v)+q\int_s^R b_r\,dr \quad(0<s<R).               \tag{6}
\]
The first integral converges by (3) against every indicated test,
including varied tests. The second expression is local. Differentiating
the **actual separated fields** gives $\partial_r P_r(v)=qB_r$.
Hence
\[
        P_R(v)-\xi\,1
          =T_s^R(0)+q(K_R-K_s)+O(s^{1-\epsilon}).                    \tag{7}
\]
The left side is fixed and the second term on the right converges
with error $O(s^{1-\epsilon})$. A separating family through six shows
that $T_s^R$ converges in the finite-dimensional quotient to $T^R$
with this error, uniformly for $s<R$ below a fixed small onset.
Use exterior tests outside the largest such ball. By (5) the limit
belongs to the **finite-dimensional image** $\mathcal I$. Taking
$s$ up to $R$ in the estimate gives
$|T^R-A_R(v)|\le C R^{1-\epsilon}$, and $|A_R(v)|\le C R^{-3-\epsilon}$.
Choose $Y_R$ by a fixed right inverse of $q$ on $\mathcal I$.
This proves the weak identity and the local bound. The construction
can be implemented by reading $T^R$ from the left side of (7)
minus $qK_R$ on the same separating family.

### Energy bounds and the commutator

Apply Operator expansion Theorem 2 to (3). Its error is bounded
by $Cr^{-\epsilon}$ in $\|\cdot\|_{-l_0}$ for a fixed $l_0$.
The energy-weighted form for a centered point field in the finite
output space is also bounded by a constant times its coefficient
norm. For example use (6) there at $t=(1+E)^{-1}$ on both sides
of the spectral cutoff $H\le E$, then sum dyadic energy blocks
with a sufficiently large weight. This also pays for an equivalent
choice of the expansion within the error in (3). Thus the integral
in (6) defines a form in that norm with bound $CR^{1-\epsilon}$:
integrate the matrix elements first and use the integrable norm
majorant. Measurability follows first between separated Euclidean
words from the continuous coefficients, then by density in the
weighted representation.

Since $\|Q\psi\|+\|Q^*\psi\|\le C\|(1+H)^{1/2}\psi\|$ and the
charges commute with the heat operators, one extra energy weight
on each side gives the same estimate for $\delta_Q K_R$. To identify
this commutator test between separated words with a positive heat
margin on both sides. The separated Ward identity moves $Q$
to these words with precisely the adjoint signs, by
[Symmetry Theorem 4](../overlap_adjoint_20261205/overlap_schedule_symmetry_dec26.md).
This works for the subtracted integrand and hence for its integral.
Equation (7) in the limit then gives (1) on that family. It is dense
in each fixed energy graph norm when all positive heat margins are
allowed, by heat smoothing of the dense separated words. This proves
(1)–(2). Neither $Q$ nor its restriction to the orthogonal complement
of the vacuum has been inverted.
## 2. Primitives for every completed power

Fix an open box in positive Euclidean time with closure still in
positive time. All marks initially have smooth compact profiles
$f_i$ in the box. Put $F_i=\int f_i$, fix another such profile $b$
of integral one, let $S_0=1$ and $S_1=\varphi(b)$. Then there is
an insertion $U_m$ supported in the box, obtained by charge
descent and the subtractions above, with
\[
 T^*\Big(\prod_{j=1}^m\varphi(f_j)\Big)
       =\xi^{\lfloor m/2\rfloor}\Big(\prod_j F_j\Big)S_{m\bmod2}
                                    +q U_m .                         \tag{8}
\]
This is an equation beside arbitrary separated exterior fields.
On positive-time vectors it holds with $[U_m]\in D(Q)$ and
$qU_m$ represented by $Q[U_m]$.

**Construction.** Move the profiles, one at a time, by
[Charge on a source (2)–(3)](charge-source.md) to $F_j$ times
unit bumps supported in small disjoint balls. Each difference is
the variation of the explicitly integrated current. This includes
$F_j=0$. For $m=1$ take the destination $b$. For $m\ge2$ place
the first two balls at distinct equal-time points $z+Rv,z$ in
one smaller box and the other balls in its exterior. The latter
can all be earlier than the first two with fixed positive time
margins. Center the first two bumps at the indicated points and
shrink them to point masses. This last step is also an exact
variation. Indeed for $f_s(x)=s^{-4}f((x-z)/s)$,
\[
       \partial_s f_s=-\sum_\mu\partial_\mu
                            \big((x-z)_\mu f_s/s\big).
\]
The four current profiles inside the derivative have uniformly
bounded $L^1$ norms. On all other separated tests the current
readings are uniformly bounded by off-diagonal smoothness. The
same holds in the positive form by using the reflected cluster
with its positive margin. The current integral down to zero thus
converges, and the charge identity passes by closedness. Its
sign for the difference of the larger and smaller bumps is plus.

Apply (1) to the resulting pair beside the remaining separated
marks. Its scalar contribution is $\xi$ times that shorter word.
The other term is $q$ of the primitive in (1) times the remaining
marks since they are all closed. To see convergence of this
primitive on the positive-time vector directly, keep the other
marks earlier as just specified. There is a fixed interval between
them and the pair. Sandwich the pair remainder between two fixed
heat factors in this interval and the vacuum on the right.
The bound (2), or its integrand bound from (3), then gives norm
convergence. The finitely many earlier fields with fixed gaps are
bounded between the remaining heat factors by
[Operators (1)–(2)](../overlap_adjoint_20261205/overlap_schedule_operators_dec26.md).
Leave a positive time margin to the reflection plane. The same
reasoning applies to the variation, or one may move it to the
separated test words. Induct on the shorter word in the original
box. This proves (8) with only finite sums of primitives and
convergent integrals. Reflections give the statement with signs
and spin labels exchanged.

Consequently the class of the *calibrated* lattice exponential
in the indicated insertion complex has the representative
\[
       \cosh(t\sqrt{\xi}\,F(f))\,1+
       \sum_{j\ge0}\frac{t^{2j+1}\xi^j F(f)^{2j+1}}{(2j+1)!}
                                                   \varphi(b).
\]
This is a coefficientwise statement, also at $\xi=0$. It applies
to the full lattice limits in (1) of the source note. It does
not assert that either $1$ or $\varphi(b)$ is a complete list
of generators in the pointlike filtered complex. The primitives
in (8) can use a finite region. In particular an arbitrarily
small support does not give an engineering-dimension bound
for a primitive at one point.
