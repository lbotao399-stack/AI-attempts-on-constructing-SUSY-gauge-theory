# Transporting the two microscopic marks through operator mixing

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap E12.2. Operator Li Botao, OpenAI Codex GPT-6.
Use [Mass §1](mass.md), [Chain](../../overlap_e12_physical_draw_actions_20261229/chain.md)
and the hypotheses of [Ward §1](../overlap_full_action_ward_dec26.md).
Keep their current, charges, common trajectory and product.
The starting idea of separating the two signs of the change in the
number of gluinos is due to Claude Opus 5.6 in
[Degrees, §§1–2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/afcd61c4a27449fbb22a00bacc34b9d19770e9fb/n1/research/overlap_adjoint_20261205/overlap_two_generator_degrees_dec29.md).
We derive a microscopic implementation and test it against the
separate short-distance actions. We use no convergence result
from that proposal.

## 1. Tag the two velocities before any substitutions

Use a nonzero scalar $z$ to count the original gluino occurrences
in a polynomial. Write $r_z$ for substitution of $z\lambda$ for
$\lambda$ with the links fixed. When using the independent
centering variable, replace $\chi$ by $z\chi$ too, so
$\psi=\lambda+\chi$ is homogeneous. This is a change of
coordinates in a finite calculation. No change of coupling,
current, boundary condition or integration law is being proposed.

Take $L,G$ as in [Chain (1)](../../overlap_e12_physical_draw_actions_20261229/chain.md).
On the original word, including its link-dependent coefficients,
$$
 \begin{aligned}
 r_z(L+q_NG)r_z^{-1} &= z^{-1}L+zq_NG,\\
 \left.\frac{d}{dz}r_z(L+q_NG)r_z^{-1}\right|_{z=1}
     &= -L+q_N G .                                                   \tag{1}
 \end{aligned}
$$
Indeed on a word of degree $k$, the left derivative at the $j$th
letter gives $z^{-k}(-1)^{j-1}$ times the deletion. The coefficient
$2 Z_N\gamma(F)\epsilon/(h_Nt_N)$ is untouched and the remaining
letters give $z^{k-1}$. For the link derivative all $k$ letters
remain. The velocity gives one more, at either end, with the
coefficient $Z_Ng_0^2/(2h_Nt_N)$ of Chain. Its sign after moving
it to the front is positive, including at an interior hit.
A negative link occurrence has the usual inverse derivative.
In particular the two coefficients in (1) are the actual
[Finite (2)–(4)](../full_amputated_susy_contacts_dec07.md)
operations on arbitrary original polynomials. They are fixed
before the use of an equation of motion or a projection on fields.

The infinitesimal scaling on centered fields is also an exact
integrated insertion. The two equations of
[Euler (1)–(2)](../overlap_variation_euler_dec27.md)
at the identity spin matrix give, for the even counting operation
$\psi^a\partial_a$ with left deletion of the abstract slot $a$,
$$
 -\lambda^TCD\lambda+\chi^TC\chi+2\operatorname{tr}1
 \quad\longmapsto\quad \psi^a\partial_a .
$$
Each trace counts one copy of the spin, color and site slots.
The two skew double deletions cancel. The statement is on the
whole integrand, including its pullbacks. We need only this
finite identity. There is no separate passage to a limit for a
product of this extensive insertion with an equation.

More generally a value of a word $P$ in the new coordinates
is the original value of $r_z^{-1}P$. This follows by the
exterior change of variables including its top-degree factor.
It holds on an undivided polynomial even when the vacuum coefficient
vanishes. In particular an ordered contraction of two scaled
coordinates in the transported functional has coefficient $z^{-2}$
times its old value. Equivalently the map from two letters to
the scalar in the transported calculation has weight $z^{-2}$.
Keep the field-order sign of [Words (3)](../overlap_occupied_words_dec24.md).
This rule also covers the independent centering contraction.
If an intermediate slot is retained the two maps meeting that
slot use inverse coordinate changes. They must refer to the
**same** slot and the same draw.

## 2. A calculation with finite matrices

A physical input has a specified number of gluino slots in
[Fields (2)](../overlap_fields_all_dimensions_dec25.md).
Use these coordinates before imposing equations, extending
linearly from the types. A derivative of its profile carries
the same count. A scalar has zero. We give the proof also for
any fixed triangular system of such input and output coordinates,
with bounded inverse and convergent entries in the two limits,
preserving parity and not raising the total top. Count the slots
of the named input coordinates in that system. The system used
in the short-distance test is specified in [Symbols §1](symbols.md).
No assumption of a degree decomposition of the interacting
quotient is made.

Keep the primary rows and incidents of
[Marked §§1–4](../overlap_marked_action_dec29.md).
For a physical block of nonempty incident set $A$ with tops
$\Delta_i$, its maximum weight and its total input count are
$$
 W_A=\tfrac92+\sum_{\substack{i\in A\\\mathrm{incident\ labels}}}
                (\Delta_i-4),\qquad
 n(A)=\sum_{\substack{i\in A\\\mathrm{incident\ labels}}}k_i ,
$$
where $k_i$ is the number just described. For each normal
multi-index $\beta$ take the full field and number in
[Marks (1)](../../overlap_e12_physical_draw_actions_20261229/marks.md),
of top at most $W_A-|\beta|$. Denote these blocks by
$k_N^L,k_N^G,k_N^{V_J}$, where $V_J$ uses the **positive**
current derivative. The last section specifies the normal
coordinates. A number includes its full linear functional at
finite cutoff. Retain the actual representatives also in a
product with further labels.

Carry (1) through the **separate** rooted calculations of
Marked (8). The following describes the transport without a
choice of which internal contraction to discard.

1. At each input or output use the diagonal change multiplying
   a basis element with $l$ open gluino slots by $z^l$. At an
   internal space without a preferred slot basis one may use the
   identity. Conjugate every map, also a reading, projection,
   change of basis or inverse. Thus an entry from counts
   $l_1,\ldots,l_p$ to $l$ acquires
   $z^{l-\sum_{\mathrm{input\ slots}\ j}l_j}$.
   In particular a column that mixes degrees acquires that
   factor entry by entry. Internal history, link and position
   variables are unchanged.
2. In the exponential of [Products §4](../overlap_schedule_products_dec26.md)
   this replaces the exponent by its $r_z$ image on the inversely
   changed inputs, including the scalar. The marked coefficient
   of its derivative has the same rule by (1) and the exact product
   rule. In the centered equation conversion use
   [Equations (16)–(18a)](../overlap_schedule_field_equations_dec26.md)
   with the transported contractions. In particular the ordered
   cross and the final two deletions of Marked (2) both occur.
   The equation products at a zero of the collar are the
   undivided weighted derivatives. Neither equation requires a
   division by a conditional field weight.
3. Carry the incident maps of
   [Current (5)](../overlap_marginal_current_dec27.md) and the
   independent projection of Marked §3 with the same changes.
   The **external variation parameter** has count zero. When the
   current or an equation is entered as an extra field for a
   reduction, keep the map from this parameter to that field.
   The parameter is not an additional gluino input of $A$.
   If $Y$ is an unmarked observation keep the exact secondary
   subtraction of Marked (5).
4. Use [Null (15), (18)–(21)](../overlap_schedule_null_operators_dec26.md)
   with every null space, complement and detector carried along.
   For instance, if the original linear system is $Bv=b$,
   changes $D$ on the solved coordinates and $H$ on the equations
   give $(HBD^{-1})(Dv)=Hb$. This holds also for a subsystem of
   independent tests. A complement projection $P$ becomes
   $DPD^{-1}$. There is no commutativity hypothesis on $P$.

For each joined slot of count $l$, the factors $z^l$ and
$z^{-l}$ cancel exactly. This applies to shared substitutions
in the sense of [November, Proposition 118.6 and Lemma 118.7](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
pp. 954–955, with the whole ordered insertion. At a split in
the recursion, an earlier block on $B\subsetneq A$ with output
count $j$ contributes $z^{j-n(B)}$. The further insertion contributes
$z^{l-j-n(A\setminus B)}$. Their product is $z^{l-n(A)}$.
The earlier-incidence term with multiplier
$\theta(A)-\theta(B)$ in Marked (3) is unchanged except for the
same product. Here $\theta$ detects intersection with the chosen
marks. All permutations have their old signs since the tag is even.
At the end one inserts the result beside the **original**
complementary product. No tag is applied to external spectators.

In particular both calculations give finite Laurent polynomials.
Writing $[l]$ for the coordinate of the stated output count, their
values satisfy
$$
 \begin{aligned}
 [l]k_N^\alpha(z)&=z^{l-n(A)}[l]k_N^\alpha(1),
                 \quad \alpha=L,G,V_J,\\
 k_N^L(z)+q_N k_N^G(z)&=-k_N^{V_J}(z).                            \tag{2}
 \end{aligned}
$$
The first equality is an implementation with the original
microscopic variation (1), also computable at the two open ends.
It does **not** imply that a moving term has the degree change
of its original velocity. For example an extra contraction can
change $+1$ to $-1$. The second equality follows from Marks (1).
No limit of an individual internal history has been taken.

## 3. Subtract only the wrong powers

Here is the finite local prescription. Use the two expansions
from §2 separately. In the gluino operation subtract the strictly
positive powers of $z$. In the gauge operation subtract the
strictly negative ones. Transfer each subtraction to the other
row with its exact coefficient in (2). Equivalently require that
the gluino block vanish at infinity, the gauge block at zero,
with no other Laurent singularities. This is a condition on
mixing of the two local products. Both literal operations in (1)
already obey it.

Write $[\,\cdot\,]_{>0}$ and $[\,\cdot\,]_{<0}$ for the two
parts of a Laurent polynomial. The exponent $l-n(A)$ is odd,
since the operations are odd, including when $l=0$ for a
number. There is no constant. The required change of the gauge
block and the resulting two blocks are therefore
$$
 \begin{aligned}
 \Delta_N(z)&=q_N^{-1}[k_N^L(z)]_{>0}-[k_N^G(z)]_{<0},\\
 \widehat k_N^L(z)&=k_N^L(z)-q_N\Delta_N(z)
                        =-[k_N^{V_J}(z)]_{<0},\\
 \widehat k_N^G(z)&=k_N^G(z)+\Delta_N(z)
                        =-q_N^{-1}[k_N^{V_J}(z)]_{>0}.             \tag{3}
 \end{aligned}
$$
Evaluate at $z=1$ after taking parts. The first line only uses
the separately calculated rows. For uniqueness a difference
of two solutions has gluino part supported in negative powers
and gauge part supported in positive powers. Their weighted
sum is zero as a polynomial, so each vanishes. In particular
a nonzero entire change at one end cannot be silently added to
an expansion required to vanish there. This uniqueness is for
the stated prescription, with the coordinate systems carried
as in §2. The last two expressions correspond to Degrees (4)
in homogeneous coordinates.

A direct computation can use a finite Fourier sum. If the largest
absolute exponent is $b$, take the $2b+1$ roots of unity. Multiply
by $z^{-m}$ and average to obtain the coefficient of power $m$
for $|m|\le b$. For any different power $j$ in the range the
sum is zero since $0<|j-m|<2b+1$. All evaluations use the original
normalized integral with finite coordinate maps. No complex
physical coupling is needed. The powers can also be read off
without sampling by (2).

**Separate passage to the limit.** At fixed input list and top
there are finitely many powers and coordinate maps. Use the
separate estimates of Marked (6), (8), including the inverse
ratio bound for the gluino row. In a changed basis use its
finite operator norms on each argument and the output. At fixed
large period the coefficient differences are bounded by a fixed
multiple of the errors of those estimates plus the differences
of the finitely many convergent matrices and coefficients.
The scalar is tested in its finite-order norm on the relevant
profiles, using the uniform boundedness and testwise convergence
in Null (21), not norm convergence of the distributions to the
limiting integral. For the volume limit use the same argument
on local tests. Thus the first line of (3) is bounded on the
successive tails and has separate limits. Here $q_N\to1$ and
$|q_N|^{-1}\le2$ eventually. The argument is uniform on every
fixed compact annulus in the tag. It never uses a bound at the
poles of the *unseparated* polynomial.

## 4. All coordinates, sublists and changes of products

Use the supercurrent profile at $x_0$ as in Ward. On a singleton
at $x_i$ take $x_i$ as common point and $x_0-x_i$ as normal
coordinate. On larger incident sets one can use Marks §1.
For precision, convert the singleton from the coordinates of
Marks by the exact identity for its original multi-index $\beta$,
$$
 f\,\partial^\beta g=
 \sum_{\substack{0\le\gamma\le\beta\\\mathrm{multi\text{-}indices}}}
 (-1)^{|\gamma|}\binom{\beta}{\gamma}
 \partial^{\beta-\gamma}\big(g\,\partial^\gamma f\big).             \tag{4}
$$
It follows from the binomial expansion of
$\partial_{x_i}=(\partial_{x_i}+\partial_{x_0})-\partial_{x_0}$.
Carry the first derivative on the right as a derivative of
the common profile of the *output*. Carry it on a scalar
functional too. This spends $|\beta|-|\gamma|$ of the allowed
weight. On arbitrary joint tests this is the same change of
normal directions as in [Ward (1)](../overlap_full_action_ward_dec26.md).
No cutoff address is rounded. Apply (3) after summing the
fields at each such $\gamma$. In particular at $\gamma=0$
all derivatives contributing to the singleton flux have
been combined. A field in the null space can be retained in
the output coordinates. Its completion with a spectator must
still be evaluated. No removal of a null coefficient beside
a coincident spectator is implicit in (4).

In a system of input columns involving profile derivatives,
first expand the input at its own position, leaving its
declared label marked. Use the product rule on any test
multiplier. Inverse substitution uses the identical derivative
on the original test. All coefficient changes preserve the top
bounds by triangularity. In particular an input derivative of
order $r$ consumes $r$ of that input's top in its undifferentiated
terms. This is the finite substitution of Null §1. A fixed
triangular **linear** coordinate change is always used with
its inverse on the original labels. Later nonlinear changes
are treated below.

Insert the first line of (3) on each $A$ in the actual product
with the remaining positions and measured arguments by
[Marks §1](../../overlap_e12_physical_draw_actions_20261229/marks.md).
Use the full signed permutation to the front of the physical
positions followed by the measured shuffle, and the scalar
functional on the common variable. Add these insertions with
coefficients $1,-q_N$ to the gauge and gluino operations on
both sides of [Conditional (3)](../../overlap_e12_physical_draw_actions_20261229/conditional.md).
Thus the primary velocity in each is unchanged. Add
$-e_N^j$ times the same insertion to ordered breaking part
$j$ in Conditional (6). Since the six $e_N^j$ sum to $q_N-1$,
the change of the breaking sum is exactly the change of $G+L$.
The change of $-L-q_NG$ is zero. All six additions tend to
zero individually by boundedness and Parts (2).

In Marks (4) subtract the changed proper blocks too. The
contributions disjoint from the marked set cancel algebraically.
On a block meeting it the localizing test is identically one
near the diagonal to every derivative order. Thus the correction
is present once on precisely the desired blocks. This also proves
the statement on each restriction and after exact incidence
extraction by Marked (7). It leaves the unassigned remainder
as in Marks (6) and changes nothing on a physical unit. For
each elementary mark retain
[Action (1)](../../overlap_e12_physical_draw_actions_20261229/action.md),
in particular the individual link hits and the actual noise
partners. An elementary or joint graph mark does not
differentiate a second copy of the included measured factor.
Use [Bounds §§2–3](../../overlap_e12_physical_draw_actions_20261229/bounds.md)
on the finitely many resulting unvaried products. This gives
the joint graphical and profile limits, with the same square
tails and scalar restoration on all sublists. It also gives
the input to [Amputation (1)](amputation.md) by linearity.

Transport a fixed prescription under source changes by
[Schemes (1)](../../overlap_e12_physical_draw_actions_20261229/schemes.md)
on the two full operators, including the scalar derivative,
the derivative of the inverse substitution and the original
marks on unions of positions. Equivalently carry the tag by
conjugation too. The substitution is independent of the tag
in the original coordinates, so taking Laurent coefficients
commutes with it. Recounting the terms of a transformed input
from scratch could give a different finite allocation.
A curl has zero pairing with the symmetric profile Hessian.
The physical conversion of Action §2 multiplies both rows by
the same factor fixed by the two shells. There is no second
current normalization.

## 5. Limits of the identification

This gives a finite, spectator-independent subtraction for
each original variation. The primary terms are distinguished
by (1), the finite transfers by (3). It does not assert that
a bare contraction in a transferred term arose from the other
velocity. It does not require the interacting equations of
motion to be homogeneous. A representative must be specified
for the individual actions. On separated classes one may always
use a fixed section and on a product one must transport all
its contacts. Changing the splitting of the two pure rows is
additional to changing a product.

On each of the six bilinears there is only one possible
positive-weight output count, namely one. The incoming count
is two. Here (3) gives gauge zero and the negative current
block on the gluino side at every sufficiently fine cutoff.
[Mass (1)–(3)](mass.md) and [Axial (1)–(8)](axial.md)
compute the comparison to the literal shifts, including the
trace left out by the unmodified axial derivative. The next
test treats both directions on a single generator and the
leading action on every finite weight.
