# Marking the physical arguments before the substitutions

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E12.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e32dbea65a30f50886f46bf3072b7adeb596136d).

## 1. The physical blocks used for subtraction

Use [Conditional](conditional.md) and all the hypotheses
in [Chain §1](chain.md). Given a set $L_0\subseteq I$ of
physical positions, we want the action meeting $L_0$.
The derivative in Chain (3) moves the physical reading
as a whole. In particular even if only the test near one
label is kept, terms from another label can still be
present. We now extract the individual actions. The
subtractions in this step come from **strictly smaller**
physical lists. No coefficient is obtained by demanding
the answer on its own list with these spectators.

For a nonempty physical set $A$ put
$$
 W_A=\tfrac92+\sum_{i\in A}(\Delta_i-4),\qquad
 \xi_i=x_i-x_0,\qquad
 h_{A,\beta}=\left.\partial_\xi^\beta h\right|_{\xi=0}.
$$
Here $x_0$ is the distinguished root, fixed under the
relative derivatives, and $\Delta_i$ is the top of
position $i$. Use the original derivative coordinates
of [Null (5)–(6)](../overlap_adjoint_20261205/overlap_schedule_null_operators_dec26.md).
All other positions are fixed before restriction.

Use the two independently computed polynomial blocks
of [Marked (3)–(8)](../overlap_adjoint_20261205/overlap_marked_action_dec29.md),
on the list $A$ alone. Write $k_N^V(A,\beta)$ for
the pair consisting of its field coordinate $c_N$
and its scalar functional $\sigma_N$, with $V=V_J,U_*$.
This calculation includes the primary incidents in
Marked §3, the recursion of Null (18)–(21), the projections
there, all derivatives on the original test and the
translation of the numbers. In particular it does not
just differentiate a singleton stencil. For the actual
input rows of Chain (2) put
$$
 \begin{aligned}
   k_N^L&=(Z_N/\beta_*)\left(k_N^{U_*}-\lambda_* k_N^{V_J}\right),\\
   k_N^G&=-q_N^{-1}\left(k_N^{V_J}+k_N^L\right).
 \end{aligned}                                                     \tag{1}
$$
This is Marked (8) with the gauge minus. Thus there
is a direct microscopic calculation of every coefficient
in (1). Its limits are zero and minus the block of
$V_J$, respectively. For the first line this follows
from the inverse ratio bound, boundedness at fixed
large $d$ and the scalar convergence in Marked §3.
For the second use $q_N\to1$. No cancellation of
two divergent limits is assumed.

Define $J_{\alpha,N}(A;h)$ by inserting (1) in the
**actual** common product with the physical list
$I\setminus A$ and all measured arguments. In detail,
for the field part take the entire physical product at
$t$ with the replacement field first, on the test
$h_{A,\beta}$. Use its own earlier subtractions on
the resulting list. For the number apply $\sigma_N$
in $x_0$ to that test and use the remaining physical
product. Sum over the prescribed finite Taylor indices.
Use the sign of the original permutation of $A$ to
the front of the physical list, followed by the common
shuffle of the measured positions. Keep the orders on
either side. The operations on a measured coefficient
are linear, with the parity of the variation marker
included. No independent measured mean is multiplied
into this finite insertion.

By [Frames (3)](../overlap_adjoint_20261205/overlap_frame_contacts_dec29.md)
on unvaried words, or directly
[Sewing (2)](../overlap_adjoint_20261205/overlap_joint_schedule_sewing_dec26.md),
with the finite coefficient comparison of [Bounds](bounds.md),
$$
 \lim_d\lim_N J_{L,N}(A;h)=0,\qquad
 \lim_d\lim_N J_{G,N}(A;h)=
                    -\mathfrak m_K\otimes J(A;h).                 \tag{2}
$$
Here $J(A;h)$ is the physical insertion of the limiting
field and number for $V_J$ with this sign convention.
In particular the weight bound on the field is
$W_A-|\beta|$. The number needs even output parity and
$|\beta|\le W_A$. Use the even and odd field thresholds
in Marked §3. A number integrates the root variable with
its actual test.

The positive derivative current as a **physical**
polynomial label is null in the sense of Null. By
[Current §3 and its last comparison](../overlap_adjoint_20261205/overlap_marginal_current_dec27.md)
and Null (5),
$$
               T(J(\partial f),I)(h)
                         =\sum_{\varnothing\ne A\subseteq I}J(A;h).
                                                                    \tag{3}
$$
In this notation $h$ includes $f$ and the label derivative
is applied once. The odd singleton number vanishes.
Equation (3) concerns the common local limit. The argument
does not equate different finite projections of the
null vector. The same identity on a common representative
of the source scheme is used on every sublist.

## 2. A test localized at the marks

For each $i\in L_0$ choose a compact smooth cutoff
$\chi_i(x_i-x_0)$ equal to one on a neighborhood of
zero, with support in a chosen small box. Use a periodic
lift when required. Set
$$
          H_{L_0}=1-\prod_{i\in L_0}(1-\chi_i(x_i-x_0)).
$$
In particular $H_\varnothing=0$. For $\alpha=L,G$ set
$$
 \boxed{\displaystyle
 M_{\alpha,N}(I;L_0;h)=
   D_\alpha(H_{L_0}h)-
    \sum_{\varnothing\ne A\subseteq I\setminus L_0}
             J_{\alpha,N}(A;H_{L_0}h) }                           \tag{4}
$$
for nonempty $L_0$, and set the empty mark to zero.
Equivalently omit zero tests. Insert the indicated test
**before** the shared substitutions, inside the raw
derivative and inside all finite changes in Conditional
(2). When an earlier test derivative acts, it acts on
the product. This includes the central differences in
the continuing term and those in the integrated
current subtraction, in their original placements.
In particular the unassigned derivative of the conditional
law has not been set to zero on any region at finite
cutoff. There is no derivative of a discontinuous
localization.

Only previously computed blocks occur in the subtraction,
since $L_0$ is nonempty. This operation can be performed
in increasing order of list size. In (4) the factors
$\chi_i$ are attached to the **original positions**, also
under coinciding-source changes. In source notation
differentiate with the marks still present. On setting
parameters to zero use the surviving marked subset.
Equivalently expand $H_{L_0}$ by nonempty subsets $B$
of marked sources with coefficient $(-1)^{|B|+1}$,
requiring those positions in that term. A subtraction
on $A$ also requires its positions, forbidden to be
marked, and leaves their true complement with these
same mark factors. This gives exactly the smaller
prescription on restriction.

The separate limits of (4) are
$$
 \boxed{\begin{aligned}
    M_L(I;L_0;h)&=0,\\
    M_G(I;L_0;h)&=-\mathfrak m_K\otimes
        \sum_{A\cap L_0\ne\varnothing}J(A;h).
 \end{aligned}}                                                     \tag{5}
$$
Indeed apply Conditional (5) to the fixed smooth product,
then (2) and (3). Terms with $A$ disjoint from $L_0$
are exactly those subtracted, even when further
positions in $I\setminus A$ approach $x_0$. Every
other term has
$$
                 (H_{L_0}h)_{A,\beta}=h_{A,\beta}
$$
for every derivative order, since one factor
$1-\chi_i$ vanishes identically near its incidence.
This proves (5) without taking a limit of tests of
unbounded smooth norm. It proves independence of the
cutoffs, including their shapes and radii. They can
be arbitrarily small positive **fixed** radii. Their
removal does not assert an estimate uniform over radii.

For example on two physical labels marking only the
first, a contact at the second contributes a full
product with the first field tested against
$\chi_1(x_1-x_0)h$. Its size cannot be bounded simply
by the volume of a small ball, since that product
itself has contacts. The proper block $A=\{2\}$
subtracts precisely this reading. Both the contact
at the first field and the simultaneous contact survive.

## 3. Check against microscopic physical marks

On the polynomial side one can mark before **any**
transfer at $N$ by the connected difference of Marked
(1), including the mixed skew deletion and the changes
of the preceding counterterms. Its earlier blocks use
$\theta(A)-\theta(B)$ with
$\theta(A)=\mathbf1_{A\cap L_0\ne\varnothing}$.
Its subtraction of the secondary terms on the unmarked
observation is Marked (5). Equations (6)–(8) of that
proof give exactly (5) without the measured factor,
in the same two pure conventions. Thus (4), which acts
on the actual physical pullback with elementary
measurements present, agrees in the limit with the
microscopic marked action on the physical representatives
followed by the **whole** measured reading. It includes
the charge-dependent signs of both operations. This
is a comparison of two procedures. No transfer of an
individual bare contact alongside an elementary product
from $N$ to $t$ was presumed.

There is also a direct detection check. Use product
profiles in the measured positions with a nonzero
measured coefficient, or the empty measured test.
Suppose the limiting polynomial outputs of two
spectator-independent local rules in the chosen
complement agree on all these readings. Subtract
their rules on smaller lists first. For a nonempty
$A$ mark a member of $A$ and use relative test
$$
               g(x_0)\,\xi^\beta\chi(\xi)/\beta!,
                   \qquad \chi=1\ \text{near zero}.
$$
Use the separated detecting positions of
[Contacts §2](../overlap_adjoint_20261205/overlap_full_action_contacts_dec26.md)
in the physical list, outside the support of the
distinguished argument. No contact with them can
appear. Only the desired relative jet of the remaining
full block survives. Subtract the value without
detector times the detector mean. The number drops
out and the injective finite detector matrix recovers
the field. Then the empty detector recovers the
number on every $g$. This proves uniqueness on that
complement, including at coinciding arguments. The
test uses the same coefficients with and without
detector by the explicit rule (1), (4). A zero
measurement is not divided out to define any block.

## 4. Multiple incidences and the remaining finite term

For a nonempty $B\subseteq I$ the signed sum over
nonempty $L_0\subseteq B$ of (4) with sign
$(-1)^{|L_0|+1}$ retains in the limit exactly the
contacts containing $B$. Indeed on $A$ the sum of
meeting indicators equals one minus the corresponding
nonempty-subset sum of $B\setminus A$. Subtraction of
strict supersets then gives exact incidence, as in
Marked (7). In particular one may first separate all
slots and then identify repeated fields. A sum of
single-position marks without this correction could
count a multiple contact more than once.

For $L_0=I$ the finite subtraction in (4) is empty.
Hence, writing $H_I=0$ for $I=\varnothing$, the
exact identity for the total conditional term is
$$
        D_\alpha(h)=M_{\alpha,N}(I;I;h)
                      +D_\alpha((1-H_I)h).                        \tag{6}
$$
The last term tends to zero **separately** by Conditional
(5) and (3). On an empty list this is precisely the
whole conditional remainder discussed there. On a
nonempty list every incident jet on the right of
(3) vanishes on $(1-H_I)h$. This equality retains the
finite remainder when comparing the ordered breaking
terms and gives an exactly zero action on an absent
physical mark.
