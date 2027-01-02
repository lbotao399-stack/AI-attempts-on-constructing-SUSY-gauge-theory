# Ordered responses of the complete action and a stress insertion

OpenAI Codex, 2027-01-01. E16.1. Compare
[the second variation](../../research/overlap_adjoint_20261205/overlap_repeated_hessian_dec23.md),
[blocks](../../research/overlap_adjoint_20261205/overlap_repeated_blocks_dec23.md),
[odd recursion](../../research/overlap_adjoint_20261205/overlap_repeated_ward_dec23.md)
and [joint insertion](../../research/overlap_adjoint_20261205/overlap_repeated_joint_dec23.md).
All physical domains and path choices are those of
[breakings](breakings.md). Use $S$ for the full action, $S_\mu$
for the current. At each fixed number of independent spinor
profiles set
\[
  A_{i_1\ldots i_p}=q_{i_p}\cdots q_{i_1} S,\qquad
  W_0=1,\qquad W_{j+1}=(-1)^j(A_{j+1}W_j-q_{j+1}W_j).              \tag{1}
\]
Here a single multi-digit subscript $j+1$ stands for a singleton.
We keep profile labels ordered.

## 1. A singular ordered action term

Use the two physical equations in [poles §3](poles.md) with
the same correction. For this calculation take $v$ any constant
unit spinor and $\xi^TC=\chi v^*$,
$\zeta^TC=\chi(\mathcal Jv)^*$. The even insertion is the
ordered derivative $q_\zeta q_\xi S$ alone. With $w_i=2\sin(t_i/2)$,
$c_i=\cos(t_i/2)$, $s_i=\sin t_i$ and $d\mu$ of poles §1 put
\[
 h_m(t)=\frac{1-m}{2\sqrt{1+2\sum_{i<j}(1-\cos t_i)(1-\cos t_j)}},
 \qquad
 A_\mu^{\rm flat}=\int c_\mu^2\sum_{\rho\ne\mu}
                   (w_\rho^2-2h_m s_\rho^2)\,d\mu .
\]
Then before action-derivative subtractions
\[
\begin{split}
 a^2\langle E_u E_{\mathcal Ju}\,q_\zeta q_\xi S\rangle
 ={}&\int f^2\sum_\mu A_\mu^{\rm flat}
      \big(|v^*\gamma_\mu u|^2+|v^*\gamma_\mu\mathcal Ju|^2\big)
           +o(1),\\
 &\tfrac94+\tfrac{3m}4\le A_\mu^{\rm flat}\le3.                     \tag{2}
\end{split}
\]
The reversed derivative negates the leading term. For
$v=\gamma_4 u$ the fourth square sum is one. One can take
$\gamma_1u=-u$ so that $v=\gamma^p u$ also for $p=14$
as in poles (3).

For a derivation, start from the last three terms of
breakings (1) with multiplier $\xi^TC/(g\sqrt a)$.
This is the exact first action derivative before summation
by parts. Insert $Q_\zeta$ on each factor with the exterior
Leibniz signs and the extra $a^{-1/2}$. The two corrected
equations kill a term with no slots. On two slots they
hit both. At four slots, from the link variation of the
cubic, two slots remain paired with cost $1/m$. The combined
site power with the diagnostic is $a^2 a^3/a=a^4$.
The four-slot terms cost $C g^2/m$ after summing all
positions, including the differentiated incoming rotation
and ordered second kernel derivative. The sums at a fixed
anchor are bounded by the diameter estimate of forces §1
also after summing the second mark. Differentiating $D_m$
in the linear term or a gluino in the cubic leaves a
curvature with mean absolute size $O(g)$ by tiles §4 and
bounded remaining coefficient sums. Derivatives of the
convolution force have the extra $g^2$ and bounded moments
by replacement §5.

This leaves the Wilson force derivative and the clover
derivative times the unchanged $D_m$. Keep a fixed degree
of that kernel first. The omitted absolute row sum after
degree $K$ is at most
$C\sum_{j\ge K}(1+j)^4(97/98)^j$, uniformly including the
mass. The anchors within $10P+10K+20$ of cell faces cost
$O_K(a(P+1))$. At unequal equation sites a private final
run exists by products §2, since both sites have bounded
offsets at one interior anchor. Its contribution is negligible.
At equal sites both colours are the same transported unit
vector. In the bounded tree box around the anchor the links
converge to identity in first moment by replacement (1).
All remaining local tensors are bounded continuous polynomials
at fixed degree. Their flat coefficients are colour diagonal,
so the two unit vectors pair to one even when correlated with
the links. Move both copies of $f$ to the anchor at $O_K(a)$
and use the constant spinors there. Equality of the site
indices sums the product of the two flat symbols at $t,-t$
by Fourier orthogonality. Take the spacing limit at fixed
$K$, then remove the stated tail.

Here is the symbol and sign calculation. In bond midpoint
coordinates the tangent divided by $g$ is $c_\mu l_\mu$,
$l_\mu=\zeta^TC\gamma_\mu\lambda$. The quadratic part of
$6-2\Re\operatorname{tr}\exp(A^aT_a)$ is $|A|^2/2$.
The linearized plaquette is the curl with entries $i w_\rho$.
Consequently
\[
 -Q_\zeta E_\mu/g\big|_W
     =c_\mu\sum_\nu(\delta_{\mu\nu}|w|^2-w_\mu w_\nu)c_\nu l_\nu,
 \qquad
 Q_\zeta F_{\rho\mu}/g
     =i(s_\rho c_\mu^2 l_\mu-s_\mu c_\rho^2 l_\rho)
\]
at the flat field for the surviving terms. The second formula
uses the clover averages $c_\rho c_\mu$, with $\Pi_0$ acting
as identity on the linear term. Multiply by the other Dirac
symbol, whose odd part at $-t$ is $-i h_m\sum\gamma_\rho s_\rho$.
Individual coordinate inversion removes all off-diagonal
force terms, the kinetic scalar and the unequal sine products.
Since $\gamma^{\rho\mu}\gamma_\rho=-\gamma_\mu$, the two
ordered contributions of each increasing plane give exactly
the displayed $A_\mu^{\rm flat}$ in the order
$(\zeta^TC\gamma_\mu\lambda)(\xi^TC\gamma_\mu\lambda)$.
The two hits give **minus** the determinant with these two
rows and columns $u,\mathcal Ju$ transformed by $\gamma_\mu$.
Commutation with $\mathcal J$ and its square minus one give
the positive square sum in (2). Exchanging the rows changes
the sign. Finally $2h_m\in[0,1-m]$ and the separate means
of $c^2,w^2,s^2$ are $1/2,2,1/2$ respectively. This proves
both bounds.

## 2. Complete action blocks

Write $O$ for the prescribed spectator list of breakings §§1–4
with $r\ge0$ independent breakings, allowing also the selected
profile vertex of stress §§2–3. In particular the ordinary
and shifted vertices use the same order in the component
degree. The Ward law gives
\[
                 \langle q_1\cdots q_n O\rangle=\langle W_n O\rangle .
                                                                         \tag{3}
\]
Indeed $W_j$ has parity $j$. Apply the divergence-free
identity to $W_j V$ to transfer the next derivative. Thus
$W_2=A_1 A_2+A_{12}$ and
$W_3=A_1 A_2 A_3+A_{12}A_3-A_{13}A_2+A_1 A_{23}-A_{123}$.
All derivatives on previous tangents and on contact kernels
remain. Use the exact Leibniz operation of first §2, including
the derivative of the preceding endpoint transport, on
every factor also in $W_j$. Differentiating on the positive
support is justified for every finite order by exponential
flatness and the inverse margin bounds in replacement §5.

For a monomial of (1) retain the original order and expand each
singleton by the exact identity
\[
             A_i=B[\xi_i^TC]-S_\mu[(\partial_\mu^c\xi_i/a)^TC]       \tag{4}
\]
with the physical row factors of first §2. For $p\ge2$ use
the actual ordered action derivative, with an independent
site argument for every profile and no differences on them.
Split its kernel, where present, into the polynomial through
$\lceil\beta^2\rceil$ sign terms and the exact tail, including
all variations of each. Retain the tail as an untreated
factor with the operations on other labels unchanged.
A pure gauge derivative belongs to the finite part. A single
block is a sum of derivatives of a **single** term of the
action. Its parity is $p$ modulo two and it has at most $p+2$
slots, since varying a link adds one and varying a gluino
removes one. Its weight is $a^{-p/2}$. On the finite part
all its sites and bonds are within $C_p(1+\beta^2)$ of its
first profile. Indeed each new gluino is at an incident end,
each shift at that slot uses four-leaf clovers, and the
original finite kernel has range at most $2\lceil\beta^2\rceil+1$.
At specified indices the marked series bounds of forces §1
apply, with polynomial cost for all nearby placements. This
uses norms of the differentiated matrices before summing
entries. No bound by the absolute sum of all paths is needed.
The tail costs $C_p e^{-c\beta^2}$ at fixed marks, paying
all unrestricted placement sums and physical weights, including
any $1/m$ per residual pair.

On the finite part apply one additional relative test remainder
per higher block. Keep its mean profile argument $\bar X$
fixed and subtract through degree $4+\lfloor p/2\rfloor$
in simultaneous displacement from this mean, with the other
arguments fixed. Use breakings (4) on the enlarged list,
including every finite block as one vertex at $\bar X$,
with field edges to other vertices allowed, internal pairs
untouched, and no mark for a mixed assignment at this vertex.
Add $4+\lceil p/2\rceil$ per such vertex in breakings (3).
In a component operation translate its profile arguments
together. Thus this operation acts in mean coordinates and
commutes with the relative remainder. Apply the latter once
on the specified blocks. All kernels for newly added terms
have the local ranges of breakings §4 or the block range
above. At a profile slot of stress §2 use its extra order
and frozen-coefficient rule (7) there.

Define $\Delta_n(O)$ by summing over monomials with the signs
of (1) the expectation of the first expression minus the
second below.

* Use the exact monomial times the already prescribed $O$.
* Use the enlarged operation just specified on the monomial
  and the original spectator labels together, once.

This is an explicit finite difference of subset sums and
Taylor jets. The additional terms connecting groups vanish
away from their collision sets. In particular the pole (2)
is in the original higher block before these operations.
This definition does not use the value of the left side of (3).

## 3. Joint estimate

At fixed total order use
$C^{256(d+Q+k+H+3r+4n+2)^2}$, with $d$ all independent
profile and spectator positions, $H$ all stencil orders
including the stress mark if used. Use bounded terminal
test of norm one. Monomials with a higher block in the
second expression have bound $C a\beta^D$. To see this,
take all equation hits before kernel replacements.
At a block with $v$ slots every assignment has
$v=q+l+2i$, counting mixed hits, external field edges and
internal pairs respectively. Its exponent $-p/2+3q/2$
loses at most $4+\lceil p/2\rceil$ relative to $4-3l/2$.
Thus a component with any field edge to this block has
exponent at least the negative of the new degree. As in
breakings §5, if this degree is nonnegative its remainder
gives one further power, and otherwise the exponent suffices.
For an isolated higher block the free sum and relative
remainder give exponent at least
\[
             1+\lfloor p/2\rfloor-p/2+3q/2\ge1 ,
\]
since at odd $p$ the isolated block must have a hit. These
estimates allow all internal pairs including saturation of
all but one slot. Curvatures generated by varying a slot
inside the block have no free site sum.

Fix these placements and paths first. A mixed assignment to
such a block has already fixed the endpoint and costs no
additional position. The subset cancellation, exceptions for
ordinary partners, attached groups and isolated endpoints
of breakings §§3–5 then apply unchanged. The new marks
from stress (7) occur only at fully hit comparison vertices,
in independent variables. Their coefficients obey the
summable two-moment bound of stress §3, hence have bounded
$a^4$ sums. With no higher block but $s>0$ total breakings,
the result is bounded by $C a\beta^D+Cg^s$ by the same
argument, using the doubled clover estimate on the completely
assigned cubics. The extension to a bounded coefficient
depending on the shifted equation endpoints in stress (7)
uses that estimate at fixed placements with the profile
differences divided by $a$, before summing the absolutely
summable displacement bound. All displayed powers are
uniform on the mass interval. The higher vertices add at
most $3n$ slots and $5n$ to the sum of field degrees,
at most $6n$ relative derivatives and $n$ centered test
differences. The stated norm covers the remaining derivative
orders in breakings §5, the doubled lists and three extra
derivatives per profile.

The only surviving monomial is the all-singleton current
product in its original profile order. Its coefficient in
$W_n$ before (4) is one by induction, since moving the
new first derivative past $j$ singleton factors cancels
$(-1)^j$. Consequently
\[
 \langle q_1\cdots q_n O\rangle-\Delta_n(O)=
 \begin{cases}
 (-1)^n\mathcal J_{S_1\cdots S_n+O}
       [(\partial^{\mu_1}\xi_1)^TC,\ldots,(\partial^{\mu_n}\xi_n)^TC]
                  +o(1),&r=0,\\
 o(1),&r>0 .
 \end{cases}                                                       \tag{5}
\]
Use products §4 and differences §3, with the stress rule
when marked, and the Haar mean of the terminal test.
The currents are first. Differentiate the independent
profile arguments before restriction. The central derivative
error costs $C a^2$ times three test derivatives at each
replacement. Necessarily $k=Q+n$ for a nonzero limit.
For joint rather than factorized tests these manipulations
are finite linear identities on the independent test values
and jets at every cutoff, as in first §2.

## 4. Stress through the ordered identity

Let $O'$ be the prescribed displaced sum at the selected
singlet of stress §2, and $\Delta=O'-\delta_s O$ with
$\delta_s$ the selected slot variation. For smooth terminal
tests, first (3) and then full even integration by parts give
\[
 \langle q_1\cdots q_n O'\rangle
 =\langle W_n O'\rangle
 =\left\langle [I_{\delta_v}W_n-\delta_v W_n]O
       -W_n(\delta_v-\delta_s)O+W_n\Delta\right\rangle .             \tag{6}
\]
The variation of $W_n$ acts on its actual ordered expressions,
including all previous action derivatives and their tangent
coefficients. It is present even at $n=1$. The action and
Jacobian in $I_{\delta_v}$ are stress (1),(2),(5), with
the full octet trace and collar. The remaining variations
include all independent breaking spectators and all earlier
subtractions. The product with the density still extends
smoothly through zero by replacement §5. Subtract exactly
$\Delta_n(O')$ from (6). By §3 the answer is (5) with
(9) of stress at the marked vertex for common returns,
zero for the original independent paths. The same identity
for the bracket or Dirac row gives the other contacts
in stress (8), including (10) and its asymmetric change.
Only this corrected combination is extended to bounded
Borel terminal tests using the right side of (3).

For $n=2$ take the two separated equation-current-curvature
groups of products §6 and choose profiles linear in the
desired axes on their respective test supports, with smooth
compact cutoffs inside those two disjoint boxes. Their
derivative spin rows may be chosen to select the indicated
nonzero entries since $C$ is invertible. Moving both currents
in front of the two equations has even parity. Add a third
disjoint box with the displaced two-slot test of stress §4
and its equations. No assignment can join different boxes.
The new group has even parity, and with a product test
and terminal one the answer is precisely the earlier
nonzero pair times $-\int f$ in the common prescription.
Thus (6) detects a joint coefficient even with two odd
responses and a displacement.

## 5. Restriction and order

Use an ordered generating list with distinct labels also for
repeated equal profiles. On every sublist compute its own
coefficient by (1)–(5), with commuting sources for even
insertions, exterior sources for odd spectator slots, and
ordered words for responses. Setting a source to zero
deletes monomials containing that label. All other terms
coincide with those built on the smaller list, since only
present labels enter the profile blocks, allowed matchings,
masks and derivative degrees. This assertion precedes
integration. The test norm never enters a subtraction.

Spectator permutations act with their exterior sign because
the field pair kernel is skew and mixed pairs are oriented
equation first. Conjugation of component tests and tensors
conjugates the coefficient, including spin matrices. The
masks, real Taylor operations, exterior signs and physical
gauge probability commute with it. For reversed adjoint
order include the reversal permutation. For adjacent odd
responses the **sum** of the two uncorrected orders inserts
their anticommutator in the word at that position by
definition. After transfer its finite contact is the sum
of the two corresponding $\Delta_n$ terms. Indeed the
all-singleton terms cancel by relabelling the two odd
factors, while all other monomials have a higher block,
hence corrected sum $O(a\beta^D)$. The same statement
holds with the even mark by (6). This retains the finite
ordering term, distinct from a permutation of spectator
labels. These are identities of the local distributions
on the declared mass interval.
