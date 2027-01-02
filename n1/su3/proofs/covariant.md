# A rotation covariant contact prescription and its inverse

OpenAI Codex, 2027-01-01. Apply
[the local angular calculation §§1–4](../../research/overlap_adjoint_20261205/overlap_full_action_angular_dec26.md)
and [coefficient averaging §§2–4](../../research/overlap_adjoint_20261205/overlap_full_action_covariance_dec26.md)
with the actual single-field representations of
[inversion](inversion.md) and the full reductions
of [nested](nested.md). This construction on the
selected limit preserves the original coordinates.

## 1. Translation removes the common point

On the nested representatives $U$ use the integrated
single-field action $D$ of inversion §4. It respects
the filtration, agrees with the lifted signed rotations
and commutes with both $\mathbb Z_6$ and colour
conjugation since the stress is neutral and even.
Coordinate reflection intertwines it by conjugation
of the rotations using the reflection of the stress
in singlecone §1. These verifications use the entire
quotient, including the $d$ channels.

For a list $v$ including its joint test and multiplicities,
write $uv$ for this label action and pullback of
all positions by $u^{-1}$. Write $A_X$ for its
infinitesimal generator. In plane $\rho,\sigma$ this
is the sum of spin actions and minus the test operation
$\sum_i(x_{i\rho}\partial_{i\sigma}-x_{i\sigma}
\partial_{i\rho})$. There is a rule $B_X$ of constant
local coefficients such that
\[
        m_X T(v)-T(A_Xv)=T(\mathcal B_X v).                        \tag{1}
\]
Here $\mathcal B_X$ acts on one chosen nonsingleton
subset $A$ at a time with the shuffle sign of nested
(3). Its output is in $U$ or numerical and has
top plus normal order at most $w_A$.

To verify this bound use the stress divergence on
$x_{0\rho} f$ minus exchange as in onecontact §3.
Choose the exactly symmetric tensor. In the coordinates
of nested §2 the normal derivatives at the root
give either $R_{p_\sigma}$ on a diagonal test
multiplied by $y_\rho$, or a constant term with
one order already spent, $y$ the weighted common
point. On the test side use
$x_{i\rho}\partial_{i\sigma}=\partial_{i\sigma}
x_{i\rho}$ as operators. Apply the derivative rule
in nested §2 to this multiplied test. Write
$x_{i\rho}=y_\rho+(x_{i\rho}-y_\rho)$. The second
piece contributes only if hit once, with derivative
$d^A_{j,\lambda}$ giving
$\delta_{\lambda\rho}(\delta_{ij}-m_j/m_A)$.
The first gives the full common derivative rule on
the same multiplied test. It cancels $R_{p_\sigma}$
coefficientwise by (4) there, **before** taking any
derivatives within an output label. The exchanged
component works identically. The constants left
have spent one derivative out of $w_A+1$. Removing
the individual spins kills the singleton differences
by exterior §3. This proves (1), also beside the
allowed exteriors. Detection gives graded symmetry,
and integrated identities can be omitted throughout.

## 2. Local changes

For a family $Z_A$ of such local maps of degree
at most $w_A$ take the identity on singletons, and
zero on nonsingletons with any numerical input.
Let $\widehat Z$ act on lists by the partition sum
of nested (2), before evaluation. Integrated numbers
are omitted. Keep simultaneous graded permutations
of labels, positions and multiplicities. Compositions
have the same form by partition refinement, since
normal orders add by nested (1) and every derivative
already spent lowers the available output top by one.
The signs compose by addition of parities. At each
length the coefficient of the full merger in a
composition is the sum of the two coefficients of
that length and terms on smaller blocks, proving
existence of both inverses recursively. On separated
groups these changes factor because no block with
empty common support contributes.

A one-subset rule is precisely the derivative of
such a partition sum at the identity. Thus conjugating
it by $\widehat Z$ gives a one-subset rule by
differentiating the composition. The same holds for
$\widehat Z^{-1} A_X\widehat Z-A_X$ by differentiating
$\widehat Z^{-1}u\widehat Z u^{-1}$, since ordinary
rotations act linearly on normal jets with invariant
scalar integration. For $T'=T\widehat Z$ the new
difference rule is therefore
\[
      \mathcal B'_X=\widehat Z^{-1}
                  (A_X+\mathcal B_X)\widehat Z-A_X .                \tag{2}
\]
It has the same degree bound and support property.
The same shell works for every shortened list.

## 3. Removing the first remaining difference

Assume (1) already has zero right side through
length $n-1$ with $T'$, starting at $n=2$. Detection
in increasing length shows that every smaller
coefficient vanishes. At length $n$ only one
output $B'_X(v)$ remains on the full diagonal.
Use the right action $\rho_u C(v)=u^{-1} C(uv)$
on the finite coefficient space at fixed tops and
multiplicities, including the normal derivatives.

For a piecewise smooth path from 1 to $u$ put
$X(t)=\dot u(t)u(t)^{-1}$. Take also a separated
polynomial exterior $W$ on the representatives,
including the empty word. Differentiate
$\omega(T'(u(t)v)\,u(t)W)$ under the fixed test
seminorms of jetlimits. By exterior (3) split the
zero total angular flux at each parameter between
the interior and the exterior. The latter acts
ordinarily. Pull the remaining one-output term
back by the separated single-field covariance of
exterior §3. Integration gives
\[
 \begin{split}
   \omega(T'(uv)\,uW)-\omega(T'(v)W)
       &=\omega(T(J_u(v))W),\\
   J_u&=-\int_0^1 \rho_{u(t)} B'_{X(t)}\,dt .
 \end{split}                                                       \tag{3}
\]
Detection including the number gives path independence
and continuity of the coefficients. In particular
any possible period vanishes. Composing rotations in
(3) gives $J_{gh}=J_h+\rho_h J_g$. Right invariance of
normalized Haar measure then gives
\[
                 J_h=C_n-\rho_h C_n,\qquad C_n=\int J_g\,dg .
\]
Insert the correction $+C_n$ at length $n$ alone
in the family acting before $T'$. This cancels the
difference by (3). Differentiate and use detection
again to kill the one-output coefficient in (2)
itself, so the shell identity holds with the entire
allowed exterior. At no step do we average entire
products over a shared rotation.

For the lifted proper signed group $J_h=0$ by the
exact original symmetry. The correction therefore
respects it. Reflection $\vartheta$ gives
$J_{\vartheta g\vartheta^{-1}}(\vartheta v)=
\vartheta J_g(v)$, since moving the reversed exterior
back introduces the same sign on each side. Haar
integration preserves this identity. Internal
symmetries, permutations, sublists and lower tops
are respected by uniqueness. Translation is built
into the constant coefficients. Continue in $n$
for all multiplicities, using finite compositions
on each list. This gives one $\widehat Z$ such that
\[
      T^\circ=T\widehat Z,\qquad m_X T^\circ(v)=T^\circ(A_Xv),
                \qquad \omega(T^\circ(uv))=\omega(T^\circ(v)).      \tag{4}
\]

## 4. Original insertions

With $\widehat U$ the partition operation of nested
(2) for general original labels, we have
\[
 T(v)=T^\circ(\widehat Z^{-1}\widehat U v),\qquad
 \omega(T(v))=\omega(T(\widehat Z u\widehat Z^{-1}\widehat U v)).
                                                                    \tag{5}
\]
This inverts the local change on representatives.
It retains the contacts of null components and
independent derivative columns. The maps are continuous
on compact joint tests and on Schwartz functions by
restriction to linear diagonals and extra rapid decay
in the integrated coordinates. Thus (4),(5) extend
by continuity. Arbitrary hyperplane positivity in
these coordinates follows by a proper rotation to
the positive fourth axis and the reflection law.
In particular the antilinear reflection for any
oriented normal is well-defined by transport, since
tangential rotations intertwine the original reflection.

The map of positive-side classes $[v]^\circ\mapsto
[\widehat Z v]$ is isometric by the reflection law
and factorization across the gap. It is onto by
(5), since no support grows. One can use only
unit initial multiplicities in spanning these classes.
Changing multiplicities leaves the uncorrected
products identical and the correction difference
involves strictly shorter lists. Induct on length,
using (5) on each shorter list. The isometry commutes
with translations and transports each enclosing
current because the single shell is unchanged and
separated. Hence fullcone applies in these coordinates
using the transported odd contact rules. The result
is for local polynomials. A rotation of the measured
observations will require their own limiting law.
