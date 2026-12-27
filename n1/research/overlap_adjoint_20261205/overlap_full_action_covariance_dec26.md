# A rotation-covariant choice for all polynomial products and the exact inverse change

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D06.2, D08, D12, E11, E12.2, E13.2, E14.2, E15.2, E16.2, F05 and F06.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **82d5d824ba48bfc9e8c70e57f5fbf51eb44e08f3**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use Proposition 118.6 and Lemma 118.7 on pp. 954–955
and (126.22)–(126.25) on pp. 1038–1040. In the donor
the different sites in (126.22) have a separation.
The estimates at coincident positions below use
the adjoint extension in Products, with all its
hypotheses.

* [Angular (1)–(3)](overlap_full_action_angular_dec26.md)
  **c8fba3ce8c9d555f1e94685377ab3d878ab79918**.
* [Outer (1)–(4) and §4](overlap_full_action_outer_dec26.md)
  **f6e016a76ac6be44a09e20404bb25294e8abe6dc**.
* [Ward (1)–(5)](overlap_full_action_ward_dec26.md)
  **607f2d52319db1f4cb2e03dc23d88e2f89852852**.
* [Orders (1)–(5)](overlap_full_action_orders_dec26.md)
  **5abf7d1955d0baebcec3ca7903501f2fb9090f2a**.
* [Contacts §§1–4](overlap_full_action_contacts_dec26.md)
  **8bfeb1bac0f827d795692e19a75b7237e6197959**.
* [Fields §§1–4](overlap_full_action_fields_dec26.md)
  **ba569a56e10b303433ddcf7913b4a5b994c8d2b9**.
* [Symmetry (1)–(7), §§7 and 9](overlap_schedule_symmetry_dec26.md)
  **3d37f7dc1b91786a7556e9a66f32785911267f97**.
* [Translations §§1–4, (1), (5), (9)–(10)](overlap_schedule_translations_dec26.md)
  **5f988c639db34254db83b538ce41e709b3d2a66e**.
* [Reflection §5](overlap_schedule_reflection_dec26.md)
  **beb174559c379ad9e4ffc9b8e89671e49aeee1ba**.
* [Positive energy (1)–(6)](overlap_full_action_cone_dec26.md)
  **bcb145815c642316efb7af87b585df84a3adaf51**.

## 1. The finite change to be proved

Use Angular §§1–4 and its hypotheses. Work on
the same selected four-space functional with
zero vacuum energy density. It comes from
the massless SU(2) adjoint Majorana overlap
on the trivial center background with spin
antiperiodic on all four axes and periodic
links. No change of trajectory or subsequences,
vacuum normalization or saturated terms is
made. The cutoff limit at fixed period precedes
the selected volume limit.

Use the centered representatives $U$ and the
identity as in Angular §1. A list $v$ includes
the compact smooth joint test. Its multiplicities
are one on an original list and add on mergers
as in Orders. Work with every choice of positive
integer multiplicities together. They do not
change the input product $T$.

**Theorem.** There is one family $Z$ of the
form Angular (2), with the identity on singletons,
such that, with $T^\circ=T\widehat Z$,
$$
  \boxed{\displaystyle
    \mathsf M_X T^\circ(v)=T^\circ(A_X v),\qquad
    \omega(T^\circ(uv))=\omega(T^\circ(v))
              \quad(u\in\operatorname{Spin}(4)).}                  \tag{1}
$$
Here $X$ is an infinitesimal rotation, $A_X$ its
ordinary action on the fields and test in Angular
§1, and $\mathsf M_X$ the corresponding angular
stress flux enclosing the product. The first
identity holds beside every exterior allowed
in Ward §1. The second is for polynomial
products only. It uses the actual spin action
of Symmetry, including all field mixing there.
Every coefficient on a block $A$ of the finite
change is a local field in $U$ or a number on
normal derivatives, with
$$
   \text{top}+\text{normal order}\le
           w_A=4+\sum_{\substack{i\in A\\\mathrm{labels}}}(\Delta_i-4)
$$
for the assigned input tops $\Delta_i$.
The corrections preserve parity, internal charge,
lifted proper signed axes, reflection, translation,
graded permutations and the sublist prescription.
They factor on separated groups. An inverse
on these lists of the same local form recovers
the original products. This assertion uses
a change **after** forming the original limits.
We give the resulting law on the original labels
in §4, without asserting ordinary linear spin
covariance of every original counterterm.

## 2. Integrating the first remaining difference

Suppose $T'=T\widehat Z'$ already satisfies
the first identity for lengths below $n$, $n\ge2$.
Require the symmetries of §1 on the change so far.
Start with the unchanged products at $n=2$ by
Outer §4. For every list of length $n$,
Angular (3) and detection give
$$
       \mathsf M_X T'(v)-T'(A_X v)=T(B'_X(v)).                       \tag{2}
$$
Indeed all the smaller coefficients vanish
by induction on the lengths in Angular (3),
using $T'=T$ on one slot for detection. The
right side of (2) is a single field or number
on the full diagonal, allowing finite sums.
Coefficients of this type are detected by
the tests of Contacts §2 with **separated**
local exterior words $W$, which can be taken
in $U$ by the single null identity. We retain
the full normal jet including the scalar part.

For a local coefficient $C$ of this type write
$$
          (\rho_u C)(v)=u^{-1} C(uv).
$$
The inverse on the output includes pullback
of its test and the inverse spin action. For
a number the common coordinate is integrated
with unit Jacobian. This is a right action,
$\rho_{uv}=\rho_v\rho_u$ for group elements
$u,v$. It preserves the finite space of such
coefficient arrays for given tops and
multiplicities, by the chain rule of Angular
§3. For a path $u(t)$ from the identity to
$u$ consisting of finitely many smooth pieces,
put $X(t)=\dot u(t)u(t)^{-1}$ on each piece.

Keep $W$ separated both internally and from
the whole list and rotate it ordinarily with
the list. With $W=1$ allowed, differentiate
$$
          \omega\big(T'(u(t)v)\ u(t)W\big).
$$
All tests on a compact time interval have
bounded support and derivatives of each fixed
order, also after the local substitutions.
The distribution seminorms in Translations
§3 justify the derivative. By Outer (4) a
total angular flux on this product vanishes.
Indeed every term of $T'$ is a completed
product on a smaller or equal list and the
shell can be kept around the original regions.
Split the angular flux between the two groups.
It acts ordinarily on $u(t)W$ by Outer §4 and
on the other group by (2). Thus
$$
 \begin{aligned}
   \frac{d}{dt}\omega\big(T'(u(t)v)\ u(t)W\big)
       &=-\omega\big(T(B'_{X(t)}(u(t)v))\ u(t)W\big)\\
       &=-\omega\big(T((\rho_{u(t)}B'_{X(t)})(v))\,W\big).
 \end{aligned}
$$
The second equality uses only the ordinary
rotation identity on one output and the
separated exterior. Integrating gives a local
coefficient $J_u$ satisfying
$$
 \begin{aligned}
   \omega\big(T'(uv)\,uW\big)-\omega\big(T'(v)\,W\big)
                 &=\omega\big(T(J_u(v))\,W\big),\\
   J_u&=-\int_0^1\rho_{u(t)}B'_{X(t)}\,dt .
 \end{aligned}                                                       \tag{3}
$$
Every group element is reached since the group
is connected. The first line and detection give
path independence **in the coefficients**.
They give continuity too, by fixing a finite
invertible set of probes at each finite list of
tops. The degree stays bounded as in §1. The
case of identity inputs has zero difference
by integration and the earlier orders. The
path integral is one way to obtain (3) without
a separate assumption about periods of the
infinitesimal action.

Take group elements $g,h$. Inserting the
intermediate expectation rotated by $h$ in
(3) for $gh$, and pulling the single output
back through $h$, gives
$$
                 J_{gh}=J_h+\rho_h J_g .
$$
Apply normalized Haar integration over $g$,
writing $C_n=\int J_g\,dg$. Right invariance
gives
$$
                     J_h=C_n-\rho_h C_n .                          \tag{4}
$$
This averages one finite coefficient array
at a time. Averaging an entire family of
expectations at a common rotation would in
general lose factorization of the local changes.

## 3. Symmetries and induction

Choose the correction family equal to $C_n$
on length $n$, the identity on singletons,
and zero on other nonsingletons. It has the
remaining symmetries as follows.

* The shuffle rule for permuting slots, the
  internal charge rule and compatibility with
  lower tops follow from (3) by detection on
  ordered tests. In the charge rule the
  ordinary spin action commutes with the
  original charge by Angular §1.
* For a lifted proper signed permutation $h$,
  $J_h=0$ by the signed symmetry of $T'$
  and the agreement on $U$. Hence
  $\rho_h C_n=C_n$ by (4).
* For a coordinate reflection $\theta$, let
  its action on input and output include the
  antilinear field maps, test conjugation and
  reversal of order. Equation (3) conjugated
  and reflected gives
  $J_{\theta g\theta}(\theta v)=\theta J_g(v)$.
  In returning the reflected exterior to the
  right the same parity sign occurs on both
  sides, since the local output has the parity
  of the list. The spin intertwining in Angular
  §1 and invertibility of reflection on the
  exterior tests justify detection here.
  Haar measure is preserved by this group
  automorphism, proving the reflection rule
  for $C_n$.

Translation covariance is already built into
the constant coefficients and the use of
normal derivatives. The graded and identity
rules allow this correction before $T'$ as
in Angular (2). At smaller lengths it changes
nothing. At length $n$ it adds $T(C_n(v))$,
since the new term has just one output. The
finite rotation difference in (3) for the
new products is zero by
$J_h+\rho_h C_n-C_n=0$. Differentiating this
vanishing beside separated $W$ and using the
first line of the calculation preceding (3)
shows that the new angular coefficient of
length $n$ is zero by detection. Thus the
enclosing identity now holds with the entire
range of exterior products in (2), since the
coefficients themselves vanish.

Continue simultaneously at each length for
all multiplicities and all finite tops.
The construction on a smaller top agrees
with that on a larger one, by detection
and preservation of the smaller spaces under
$D$. For any fixed list all the compositions
are finite by Angular §3 and no correction at
a larger length acts on it. This defines $Z$
and proves the first identity in (1).
The second follows from (3) at that length
with $W=1$. The choice has the additional
property that if the original procedure is
already covariant on a family closed under
the rotations and sublists and earlier changes
are trivial there, no change at that order is
made on this family. This follows by taking
the difference in (3) with all its separated
exteriors zero. Covariance just in the empty
exterior would not suffice for that conclusion.

## 4. Original labels, inverse, and positive form

For clarity let $\widehat U$ act by the
partition formula of Orders (4), including
the separated null components of arbitrary
original columns. On lists in $U$ it acts
as the identity. For any original list $v$
the following equations are identities in
the stated exterior pairings:
$$
   \boxed{\displaystyle
        T(v)=T^\circ(\widehat Z^{-1}\widehat U v),
        \qquad T^\circ(v_U)=T(\widehat Z v_U)
                  \quad (v_U\ \text{in }U).}                       \tag{5}
$$
Indeed Orders expands every original product
using its exact contacts, and Angular §3 inverts
the change on the resulting lists. The inverse
in (5) acts on the representatives. No inversion
of a null quotient is asserted. All products
and changes respect the original sublist order.
In particular a profile derivative represented
in two different ways in the input is interpreted
in the original $T$ first, with (5) retaining
all the terms of that interpretation. These
formulas describe rotations on the original
expectations, including contact mixing:
$$
       \omega(T(v))
          =\omega\big(T(\widehat Z\,u\,\widehat Z^{-1}
                                          \widehat U v)\big).
$$
On representatives the action
$\widehat Z u\widehat Z^{-1}$ is a group
action. The right side expresses the
continuous rotation in the original coordinates
with the triangular mixing on diagonals.
On any fixed list the finitely many normal
derivatives, restrictions, integrations and
test pullbacks are continuous. For Schwartz
tests the same is true by the chain rule and
rapid decay on linear diagonals, with extra
decay powers before integration over a scalar
slot. The compact identities extend by
Translations §3.

The positive form of Outer is unchanged up to
an onto isometry. In the $T^\circ$ presentation
take the classes of lists in $U$ with their
allowed multiplicities. Map each list $v$
to the old class of $\widehat Z v$, where
here the old class means the **whole** positive
form of Outer, including internal coincidences.
No block crosses a strict reflection gap and
the changes respect the reflection. Therefore
for positive-side lists $v,w$,
$$
     \omega(T^\circ((\Theta v)w))
        =\omega(T(\Theta(\widehat Z v)\,\widehat Z w)).
$$
This proves positivity and defines an isometry
on the quotient. It is onto by (5), which never
enlarges the supports. Even the span with only
unit initial multiplicities suffices. For a
different decoration, $T^\circ(v)$ differs
from the unit version by a combination of
original products on strictly shorter lists,
by (2) of Angular. By induction on length
such original products are in the span of
the unit versions, using Orders (4) and the
same triangular argument.

The isometry commutes with simultaneous
translations on their support domains. It
also transports the enclosing charges. The
single current in its disjoint shell has
unchanged representative, since any difference
is a single null there, and no block crosses
to the enclosed product. Thus Positive energy
(1)–(6) hold on this presentation as well.
One must transport the contact coefficients
in Ward along (5) to evaluate the odd actions
in these coordinates. In particular (1)
does not assert that the odd transformations
have only singleton terms. Equations (1)–(5)
give no matching to independently normalized
microscopic currents on other prescriptions
and no rotation law for fixed-grid observations.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
