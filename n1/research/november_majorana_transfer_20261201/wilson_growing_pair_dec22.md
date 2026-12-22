# Signed Wilson covariance on a growing four-dimensional tree

[Issue 270](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/270),
november-majorana-source-pressure-20261201. Wilson–Majorana C14,
D02–D04. Li Botao, operator. OpenAI Codex GPT-6 /root,
22 December 2026 UTC. [Target and input](wilson_growing_pair_target_dec22.md).

## 1. Pointwise statement

Take the [cube (1)–(2)](wilson_raw_hierarchy_dec22.md),
blob **b355ea220a50f90b3e75e1b8234eab6e4d9ee00f**,
with $a=(36\cdot3^j)^{-1}$, $N=36\cdot3^{2j}$,
$\beta=4/g^2=4\log N$, $|m|\le1/2592$. Keep the
[original action, clover and boundary conditions (1)–(4)](../stage30_20261124/wilson/ward/current_and_ward.md)
at **05529a8a27a14f7d99d927dc5f1daac5a51e85f5**.
Brackets include all gauge and Majorana variables, negative
fermion exponent and charge divisor, normalized by the physical
thermal $Z_1$. The spatial spin and the links are periodic,
the time spin antiperiodic. Use [the two ends (1)](wilson_two_ends_dec22.md)
throughout.

Let $R=\lfloor\beta^{1/24000}\rfloor$ and $1\le B\le R/100$.
Take two fine sites $u,v$ reached from a common root by paths
nondecreasing in time, each of length at most $4B$, with
adjoint transports $R_u,R_v$ back to that root. This includes
the time-first digit paths of any two sides at most $B$.
One can cancel an arbitrary common prefix before measuring
the lengths. Use planes $p,p'$ with increasing axes, and
the infinite-lattice clover projection $P^{\rm cl}$ of
[raw contact (1)](wilson_raw_contact_dec22.md),
blob **2d1df00f8f9f1c5991406ef89a9663de21c5bab2**. Uniformly
in all these data for large $N$,
$$
 \boxed{\displaystyle
 \left|\frac{\langle R_u F_p(u)\cdot R_v F_{p'}(v)\rangle}{3g^2}
                   -P^{\rm cl}_{p,p'}(u-v)\right|
             \le C B^3\frac{1+\log R}{R}.}                          \tag{1}
$$
The dot uses the three-color metric in the supplied basis.
In particular the path may turn at a time much earlier than
both endpoints, even when the two times coincide.

## 2. A path increasing in time

First take positively based elementary plaquettes. Write
$U_f=q_{0,f}1-{\rm i}\boldsymbol q_f\cdot\boldsymbol\sigma$
with Pauli matrices $\boldsymbol\sigma$ and put
$\boldsymbol x_f=\sqrt\beta\,\boldsymbol q_f$.
Let $y$ be the fixed plaquette base of plane $p'$.
On the lift use a box of maximum radius $R$ about $y$.
An increasing-time path between the two bases of length
at most $8B+O(1)$ may have **bounded** additional steps
at both ends, for instance the changes of base to clover
corners. Interchange the sites if needed. We allow a bounded
end segment to leave the time interval by a bounded number
of levels. The path does not wind.

Here is the extension to variable first base $x$ in the
box. Take the increasing path as a reference, cutting it
at one vertex per successive time level. Extend it vertically
in both directions as needed. From the reference vertex at
the starting level use the fixed short connector to $y$.
For each $x$ use the reference until its own level, then
a spatial coordinate path there, using the reversed reference
for levels before the start. At the specified first base
use the prescribed endpoint segment instead, adjusting the
cut by boundedly many levels if needed. In geometric path
language these paths run from $y$ to $x$. Write $P_x$
for the adjoint matrix carrying color from $y$ to $x$.
For the positive-link convention of the action, the product
mapping the color at the far end to the start is read along
the path from $x$ back to $y$.

Only the following properties are used.

1. Total spatial length is at most $C R$. Away from bounded
   end intervals the path uses one adjoint per transition,
   and the spatial rotations there are isometries. For
   neighboring bases the same reference stretch cancels.
2. The difference between $P_x$ and the transport to a
   neighbor followed by a return step is a sum of at most
   $C R^2$ words, each having one unscaled factor
   $\operatorname{Ad}(U_f)-1$ within bounded time distance of
   $x$. Indeed the two end paths have length $O(R)$ and
   boundedly many temporal steps, all in that time strip.
   Sort their closed concatenation by adjacent interchanges
   of different axes and cancel inverse steps. The sorted
   displacement is zero. Every interchange contributes the
   indicated factor in its actual conjugated position by
   $A-B=(AB^{-1}-1)B$. An interchange never increases the
   number of temporal steps. When the neighboring levels
   straddle the starting cut the whole comparison is in
   a bounded strip there. This argument also compares any
   two such bounded-time end choices at the same site.
3. A link based at $x$ can occur on the path to $x$ only
   within its bounded end strip, or in the merged end
   strips when close in time. There are at most $C R$
   occurrences.

All the spatial lengths here, including those in a finite
number of concatenations, fit the supplied path bound of the
two ends. The temporal count in the interior is at most
$C R$. The face error in item 2 costs $C/\sqrt\beta$ in
the signed expectation with boundedly many scaled factors
at these ends. To see this, subtract identities in the two
fundamental matrices of the adjoint action one after the
other, giving one scaled face difference times bounded
entries and $1/\sqrt\beta$. Apply the two ends to each whole
word. The fundamental crossings within the additional leaf
come in neighboring pairs. This is an estimate on each
integrated contraction, without a history-wise absolute value.

For the variable plane $p$ consider the face array
$$
          C_p(x)=\tfrac13\langle
               \boldsymbol x_p(x)\cdot P_x\boldsymbol x_{p'}(y)
                                               \rangle .
$$
Use the ordinary alternating forward difference $d$, its
counting and Euclidean adjoint $d^*$ and their covariant
versions $d_A,d_A^*$ with steps pulled back by the adjoint
links. The array $\delta_{p',y}$ is one at that face and
zero elsewhere. In the box interior, allowing the bounded
stencils, we claim componentwise
$$
       |C|\le C_0,\qquad
       |d^* C-d^*\delta_{p',y}|+|d C|
                           \le C_0 R^2/\sqrt\beta.                  \tag{2}
$$
Here and below $C_0$ or an unindexed $C$ on the right of
an inequality denotes a uniform constant. The first bound
is the two-end estimate.

### 2.1. Link integration

Use $D_{e,i}$ for the left variation by $-{\rm i}\sigma_i/2$
of the positive link $e$ starting at $x$. Put
$E=\sum_f(1-q_{0,f})$, summing independent plaquettes,
and $S_{\rm f}=\lambda^T C D_W(m)\lambda/2$, with $C$ in
this quadratic form the original charge matrix.
In $2D_{e,i}$ units the imaginary quaternion velocity is the
unit coordinate vector. The [face variation in §2](wilson_ward_covariance_dec20.md),
blob **84781d92df0e08f8aa0b8a592685a206994210b8**, gives
$$
   2\beta D_{e,i}E=\sqrt\beta\,(d_A^*\boldsymbol x)_{e,i}.
$$
For example for an outgoing velocity array $X$ the face
logarithmic velocity in the same units is
$X_\mu+T_\mu X_\nu-\operatorname{Ad}(U_f)(T_\nu X_\mu+X_\nu)$,
where $T$ here denotes the covariant shifts. Pairing with
$\boldsymbol q_f$ removes the last adjoint rotation. The
order and sign on both reversed edges are essential.

With $Y_x=P_x\boldsymbol x_{p'}(y)$, product Haar integration
by parts in the original polynomial gives
$$
 \tfrac13\langle(d_A^*\boldsymbol x)_e\cdot Y_x\rangle
   =\frac{1}{3\sqrt\beta}
        \sum_{i\ {\rm adjoint\ metric}}
            \left\langle 2D_{e,i}Y_x^i
                       -Y_x^i\,2D_{e,i}S_{\rm f}\right\rangle .      \tag{3}
$$
In components the repeated directions on the right use
the given orthonormal color metric. The differentiated
Wilson hopping is a bounded sum of **two-row** insertions
on the endpoints of $e$, with the original spin factors and
adjoint link. By the two ends its contribution is
$O(\beta^{-1/2})$. No derivative of a log Pfaffian is used.
Each hit on $P_x$ inserts a bounded generator at the end
described in item 3, costing together $O(R/\sqrt\beta)$.

When $e$ occurs in the fixed face, a hit there after removal of
$\sqrt\beta$ is the signed map on imaginary quaternion velocities
$$
        v\ \longmapsto\
              P_x\,\operatorname{Im}((\operatorname{Ad}(U_{\rm pre})v)U_f).
$$
For a backward hit take the prefix through that reversed link
and a minus sign. The prefix matrix carries the velocity to
the face base. Its composition with $P_x$ is a closed path in
a bounded time strip. Replacing $U_f$ by identity costs
$O(\beta^{-1/2})$ and replacing the closed adjoint by identity
costs $O(R^2/\sqrt\beta)$ by item 2. The remaining color trace
divided by three gives exactly the signed incidence
$(d^*\delta_{p',y})_e$. It is zero for all other links.
Finally comparing the left hand side of (3) to $d^* C$
uses item 2 once for each neighboring face, now with
two scaled endpoint faces retained. This proves the
divergence estimate.

### 2.2. The cube

Use the two swap orders in [flux §4](wilson_ward_flux_dec20.md),
blob **faa2fb288cb46f32b9db7a1ec24f5c6a09950c7e**.
For axes $\mu<\nu<\lambda$, the successive path ratios in
reversing the steps $\mu\nu\lambda$ give the exact identity
$$
 U_{\mu\nu}(T_\nu U_{\mu\lambda})U_{\nu\lambda}
    =(T_\mu U_{\nu\lambda})U_{\mu\lambda}(T_\lambda U_{\mu\nu}).
$$
The shifts here pull the full quaternion back by conjugation.
Expand each factor as one plus its difference from one.
The imaginary linear part of the right side less the left
is $(d_A\boldsymbol x)_{\mu\nu\lambda}/\sqrt\beta$.
In every other term keep two scaled face differences,
leaving any third difference as a bounded polynomial.
Multiply by $\sqrt\beta$, pair with $Y_x/3$ and use the
two ends. The cost is $O(\beta^{-1/2})$. The same item 2
comparison with the ordinary difference proves (2).

## 3. Fixing the harmonic part

Write $P$ for the orthogonal projection onto the closure of
linear curls on the infinite lattice in counting norm on
independent planes. Its multiplier is $dd^*/\Delta$ off zero,
where $\Delta=dd^*+d^*d$ is the positive scalar lattice
Laplacian on each component. This follows by exterior multiplication
by $(e^{{\rm i}k_\mu}-1)_\mu$ and its Euclidean adjoint at
momentum $k$. In particular $dP=0$ and $d^*P=d^*$. Set
$$
             H_p(x)=C_p(x)-(P\delta_{p',y})_p(x).
$$
In the interior $|H|\le C_0$, $|\Delta H|\le C_0 R^2/\sqrt\beta$
by (2). For $|x-y|_\infty\le R/4$ one has
$$
 |H_p(x)-H_p(y)|\le C_0\left(
     \frac{|x-y|_1(1+\log R)}R+
     \frac{R^4}{\sqrt\beta}+e^{-c(\log R)^2}\right).                 \tag{4}
$$
Indeed take $n=\lfloor R^2/(1+\log R)^2\rfloor$ steps of
$1-\Delta/16$, stopping on exit from the box of radius $R/2$.
The expectation error is at most $n\sup|\Delta H|/16$ by
telescoping before exit. The chance of exit is bounded by
$C e^{-c(\log R)^2}$ by the maximal bounded-increment
inequality, so for the endpoint average use an arbitrary
bounded extension and remove the stop at this cost. The
absolute sum of a unit difference of the $n$-step kernel
is at most $C/\sqrt{n+1}$ by [flux §3](wilson_ward_flux_dec20.md).
Condition on the number of choices of that axis. Its
conditional one-dimensional law after $l$ choices is
$4^{-l}\binom{2l}{l+i}$ at integer displacement $i$,
whose first difference has absolute sum twice the central
entry. The binomial lower tail for $l<n/8$ is exponentially
small. Telescoping the displacement proves (4).

For $p=p'$ we can replace the loop $P_y$ by identity at
cost $C R^2/\sqrt\beta$ by item 2, retaining both scaled
faces. The diagonal of the infinite projection is $1/2$
by symmetry of the four axes. In the thermal estimate below
put $\eta=(1+\log\beta)/\lfloor\beta^{1/12}\rfloor$.
For spatial faces [all periods (2)](../joint65_20261211/wilson_all_periods_dec12.md)
gives
$$
          \tfrac13\langle\beta|\boldsymbol q_f|^2\rangle
              =\frac{N^4-1}{2N^4}+O(\sqrt\eta).
$$
For a temporal face the convolution of its spatial bond
has kernel $k=\exp(\beta(q_0-1))$ in temporal gauge. The
sum of squares of twice the three invariant derivatives on
the relative link gives
$$
             \sum_{i\ {\rm adjoint\ metric}}(2D_i)^2 k
                         =(\beta^2|\boldsymbol q|^2-3\beta q_0)k .
$$
The multiplier of this sum is $-l(l+2)$ times the unmarked
one at doubled spin $l$. All other kernels and the joint
Gauss average are unchanged. Inserting this one differentiated
convolution and dividing by $-\beta$ therefore gives
$$
        \langle\beta|\boldsymbol q|^2\rangle
                =3\langle q_0\rangle-\mathbb E_Q[l(l+2)/\beta]
                =3/2+O(\sqrt\eta).
$$
Here $Q$ is the physical kinetic distribution from all periods
(2) and $\langle1-q_0\rangle=O(1/\beta)$ follows from
$1-q_0=\operatorname{tr}[(U_f-1)^\dagger(U_f-1)]/4$
and the bounded-width case of the two ends. This fixes the
temporal diagonal without a rotation of the thermal seam.

For $p\ne p'$ there is a spatial axis appearing in exactly
one plane. Reflect through the coordinate of $y$ on that
axis. To verify this symmetry for the fermions, take the
Wilson Euclidean spin matrix $S={\rm i}\gamma_5\gamma_i$ for
that axis $i$, where $\gamma_5$ is the product of the four
Euclidean gamma matrices. It squares to one, reverses just
$\gamma_i$ under conjugation and satisfies $S^T C S=C$
by $\gamma_\mu^T C=-C\gamma_\mu$.
The symplectic matrix has determinant one, the site permutation
uses even blocks and no time seam changes. Thus the signed
integral is invariant. A reflected face containing that axis
has reversed orientation and positive base shifted by one
step, with the exact short change of base. The other face
is unchanged. Translate the fixed base back to $y$ if needed.
For the pair at $y$ this gives the negative of the pair at
a unit displacement, up to an end path change costing
$O(R^2/\sqrt\beta)$ by item 2. The linear projection obeys
the identical signed displacement relation exactly by
reflection on oriented cells. Thus (4) bounds $2|H_p(y)|$
by its unit-displacement right hand side plus
$C R^2/\sqrt\beta$.

Combining the cases and using $R=\lfloor\beta^{1/24000}\rfloor$,
we have at the desired displacement the bound
$$
              |H_p(x)|\le C B(1+\log R)/R .                         \tag{5}
$$
Indeed $|x-y|_1\le8B+O(1)$ and all the diagonal and local
errors above are $O(1/R)$. This completes the result for
increasing-time paths with the allowed short end changes.

## 4. An earlier excursion

Order the **centers** so that $v$ is earlier than or
simultaneous with $u$ and translate its time to zero.
Follow the branch to $u$ from the root up to its first
vertex $z$ at time zero. The part from $v$ down to the
root and back to $z$ has endpoints at time zero and
one minimum plateau, allowing zero lengths. The rest from
$z$ to $u$ is increasing in time. Apply the following
argument to each chosen leaf of each clover. Keep its
bounded connector between the center and the positive
base and its signed orientation. In particular an earlier
leaf may itself touch time $-1$.

Lift the minimum plateau one slice at a time as in
[raw interval §3](wilson_raw_interval_dec22.md),
blob **34f7f7dd1bbd39ac97fb24fa9deba959d092bd78**.
Proceed in order along the plateau. For each spatial bond
replace it by the three steps up, across and down. Cancel
inverse edges as they meet, including the first and last
vertical edges bracketing a completed lift. An empty
plateau cancels directly. Continue to time zero. Write
$A$ for the original transport from $v$ to $z$ and $A_0$
for the resulting spatial one. In the telescoping sum
$A-A_0$ each term contains **one** factor
$\operatorname{Ad}(U_f)-1$ from the elementary temporal
face at the lowest transition of that term. All other
matrices occur in their actual order. A partially lifted
plateau has one remaining low portion and one lifted
portion. Thus there are at most a bounded number of slots
per transition, with just two arms away from the changed
transition. The sum has at most $C B^2$ terms, since
the spatial length is at most $8B$ and the depth at most
$4B$. Each spatial sum of lengths within a term is $O(B)$.

Use the increasing reference from $z$ to the desired first
base, extended in time with the endpoint choices of §2.
For the variable first base $x$ denote by $D_p(x)$ the
signed pair of §2 with $P_x$ replaced by the transport
from $z$ to $x$ composed with $A-A_0$ and the short
connector from the fixed face to $v$. Use the same fixed
plane and the same divisor three. For first-base times
within a fixed distance of zero, including $x_0=10$,
$$
                         |D_p(x)|\le C B^2/\sqrt\beta.              \tag{6}
$$
In fact the two scaled faces form one bounded-width end.
The earliest changed transition supplies the other scaled
face difference with its factor $1/\sqrt\beta$. Merge them
when they overlap or touch. All extra spatial paths have
length $O(R)$ and the two ends (1) applies also with this
third scaled factor. The bound is uniform over the lateral
box of radius $R$ about $v$.

For $x_0\ge10$ the earlier changed transition and $x$
give the two ends. In a term whose changed transition
is far from zero, the fixed leaf at $v$ now lies in the
interior. Use **only** its crude cost $C\sqrt\beta$ there.
It cancels the factor $1/\sqrt\beta$ of the earliest
change. In detail, expand that one interior leaf into
unscaled entries with this scalar cost. Its neighboring
fundamental pair, if present, needs only a bounded number
of exceptional cuts. Their half norms relative to the
neutral half are bounded by critical products (1) in the
two-end proof, since the pair has separation one, with
boundedly many other adjoints. The ordinary spatial maps
on these slices cost a constant by the same proof.
All other cuts continue to use Gauss power, so this
variation of two ends §3 costs a bounded factor. A leaf
touching the first group can instead be included there.
This proves, also with boundedly many extra scaled
differences or ordinary rows at the variable end,
$$
                      |D_p(x)|\le C B^2.                            \tag{7}
$$
In this last statement the extra marks have bounded width
at the later end, disjoint from the slice of $v$.

Apply (3) and the cube calculation in this half-box.
At variable times above the lower boundary no differentiated
link touches $A-A_0$ or the fixed face. The path derivative
and each local path comparison are supported at the variable
end. There is **no** incidence term. Apply (7) with the
additional marked factors there. At interior stencil sites
this gives
$$
                |\Delta D_p|\le C B^2 R^2/\sqrt\beta .              \tag{8}
$$
For definiteness use the ordinary reference with no short
adjustment at $x$ except the chosen final clover corner,
which changes time by at most one. The stencils of (8)
for $x_0>10$ then do not reach time zero. All the bounds
hold up to the lateral and upper boundary of a box of
radius $R/2$ with bottom $x_0=10$.

Use the walk of (4) for $n$ steps, now stopped also on
hitting that bottom. From the desired point with
$10<x_0\le 8B+2$, the chance of avoiding the bottom
through $n$ steps is at most $C B/\sqrt{n+1}$. Indeed
reflect the one-dimensional time coordinate on first
hitting the bottom. Conditional on its number of axis
choices, the surviving mass is a sum of at most twice
the starting height above the bottom of the unimodal
kernel used in (4). Average as there. Earlier exit at
a side or at the top costs at most $C e^{-c(\log R)^2}$
by the same bounded-increment bound. Therefore (6)–(8)
give at the desired point
$$
 |D_p(x)|\le C B^2\left(\beta^{-1/2}
          +B(1+\log R)/R + e^{-c(\log R)^2}
          +R^4/\sqrt\beta\right).                                  \tag{9}
$$
If the variable base is at time ten or below, it is at
least at time $-1$ and (6) applies directly. This use of
the half-box is important. Estimating the interior
unscaled leaf as if it were a third uniformly bounded
scaled insertion would require a different theorem.

The lifted path through $A_0$ obeys (5). A positively
oriented clover leaf has component $\sqrt\beta q^i/4$
in $F/g$, with the indicated corner change. Average the
sixteen elementary pair calculations with factor $1/16$.
Their linear terms give exactly $P^{\rm cl}$ by raw
contact (1). Equations (5) and (9) prove (1), with the
original two tree branches.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
