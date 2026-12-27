# The angular Ward identity differs from the ordinary rotation by bounded local contacts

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

* [Outer (1)–(4) and §4](overlap_full_action_outer_dec26.md)
  **f6e016a76ac6be44a09e20404bb25294e8abe6dc**.
* [Ward (1)–(5)](overlap_full_action_ward_dec26.md)
  **607f2d52319db1f4cb2e03dc23d88e2f89852852**.
* [Orders (1)–(5)](overlap_full_action_orders_dec26.md)
  **5abf7d1955d0baebcec3ca7903501f2fb9090f2a**.
* [Contacts §§1–4](overlap_full_action_contacts_dec26.md)
  **8bfeb1bac0f827d795692e19a75b7237e6197959**.
* [Flux (1)–(6)](overlap_full_action_flux_dec26.md)
  **9316e4b64ba9e0dbcae94c8efed73b8657c4bad3**.
* [Fields §§1–4](overlap_full_action_fields_dec26.md)
  **ba569a56e10b303433ddcf7913b4a5b994c8d2b9**.
* [Symmetry (1)–(7), §§7 and 9](overlap_schedule_symmetry_dec26.md)
  **3d37f7dc1b91786a7556e9a66f32785911267f97**.
* [Angular action through five, §3](overlap_cubic_rotations_dec26.md)
  **761076e776bd379ccd248d98130a9c9072e2fe91**.
* [Translations §§1–4, (1), (5), (9)–(10)](overlap_schedule_translations_dec26.md)
  **5f988c639db34254db83b538ce41e709b3d2a66e**.
* [Reflection §5](overlap_schedule_reflection_dec26.md)
  **beb174559c379ad9e4ffc9b8e89671e49aeee1ba**.
* [Algebra (5), (15)–(18), (39)](overlap_supercharge_algebra_dec25.md)
  **5d6e73239bb2937d3225e85794f27910c7446791**.

## 1. Ordinary rotations on representatives

Keep the hypotheses and conventions of Ward §§1–2,
including all coincidences in the polynomial list,
the permitted separated exterior region with its
own internal coincidences, and the selected
four-space limit. Thus the original massless
adjoint Majorana overlap has the four antiperiodic
spin axes, periodic SU(2) links, trivial center
background and one vacuum denominator with all
saturation terms. The vacuum energy density is
zero after the prescribed cutoff then period
limits.

For the moment take the labels in the nested
representatives $U$ of Orders §2 and the identity.
These representatives are identified with the
separated quotients of Symmetry §1, using a
splitting equivariant for the original signed
axes and reflections and respecting the given
charge symmetry. The finite-dimensional action
$D(u)$ of $u\in\operatorname{Spin}(4)$ there
is transported to $U$ by this identification.
It respects tops, the identity, and the
inclusions from lower dimension, and has
$D(-1)=(-1)^b$ in parity $b$. On every
multi-index of derivatives in the quotient
one uses the chain rule in Symmetry §5 and
Angular action through five §3. This is a
statement on the single fields. An independent
column in a completed product cannot in general
be replaced by a derivative of another column.

We record three intertwining properties. The
action of a lifted proper signed permutation on
$U$ agrees with the initial action by comparison
of the two covariance identities, first on the
old current multiplet by Algebra (38) and the
action there, then on the lower fields as in
Angular action through five §3, and finally
on an arbitrary field beside lower words by
Flux §1. The transformed lower words still
range over all such words. For the antilinear
action $\theta$ of a coordinate reflection
on fields one has
$\theta D(u)\theta^{-1}=D(\theta u\theta)$
by Symmetry §9 and proper signed permutations.
Here conjugation on the rotation group is
lifted from its action on the vector rotations.
Finally the preserved internal charge commutes
with rotations, either by transporting the
neutral stress flux or by the same comparison
on the current multiplet then on all fields.

Write $I$ for the ordered slots, $F_I$ for the
ordered labels and $\Phi$ for their compact
smooth joint test. We abbreviate this input
by $v$ and write $T(v)$ for the completed
product. The ordinary action on $v$, written
$uv$, applies $D(u)$ to all labels and pulls
the test back by the inverse rotation on every
position. For distinct axes $\rho,\sigma$ let
$X$ be the infinitesimal rotation with displacement
$x_\rho e_\sigma-x_\sigma e_\rho$ at $x$.
Its action $A_X$ on $v$ is the sum of the
spin actions $\Sigma_{\rho\sigma}$ on the
individual labels and the test action $-L_I$,
where
$$
     L_I=\sum_{\substack{i\in I\\\mathrm{positions}}}
          (x_{i\rho}\partial_{x_i^\sigma}
                           -x_{i\sigma}\partial_{x_i^\rho}).
$$
Use linearity for a general infinitesimal
rotation. Let $\mathsf M_X$ be the actual
enclosing angular stress flux of Flux (3).

## 2. Removal of the common position

Use the positive integer multiplicities $m_i$,
common coordinate $y$ on $A$, normal derivatives,
shuffle signs, and the output convention of Ward §1.
Define $w_A$ as there. A scalar output is integrated
in its own common coordinate. We prove
$$
 \boxed{\displaystyle
   \mathsf M_X T(v)-T(A_X v)=
    \sum_{\substack{A\subset I,\ |A|\ge2\\\mathrm{incident\ labels}}}
       \epsilon(A,I\setminus A)
          T\big(B_X(F_A)\,F_{I\setminus A}\big)(\Phi),\qquad
         \deg B_X(F_A)\le w_A .}                                   \tag{1}
$$
Each $B_X(F_A)$ is a local output as in Ward
with **constant** coefficients, multilinear
in its labels, with no explicit coordinate
multiplier. The bound includes the normal order.
It gives zero if $w_A<0$. The equality is in
all the exterior pairings of Ward.

Take a symmetric stress representative as in
Outer §4. For the $\rho,\sigma$ part of the
flux use the stress divergence at position $0$
on $x_{0\rho} f(x_0)$, with free index $\sigma$.
Subtract the exchanged expression. The two
terms with undifferentiated $f$ cancel by
symmetry in the completed product. In the
normal coordinates of Ward (1), the root
profile at the common point is $y_\rho$ and
has just the first derivative in direction
$\rho$ besides that value. Consequently the
first expression gives two sorts of terms.

* The outputs $R_{\mathsf p_\sigma}(F_A)$
  of Ward (1) have their **diagonal test**
  multiplied by $y_\rho$. This multiplication
  precedes all profile derivatives in the
  output field. Their degree bound before
  this multiplier is $w_A+1$.
* Terms with one derivative on the root test
  have constant coefficients and degree at
  most $w_A$, since that derivative has
  already used one unit in Contacts (2).

Next add $T(F_I)(L_I\Phi)$. For each $i$ use
$x_{i\rho}\partial_{x_i^\sigma}\Phi=
\partial_{x_i^\sigma}(x_{i\rho}\Phi)$,
since $\rho\ne\sigma$. Apply the rule of
Ward §2 for $F_i e_\sigma$ on the multiplied
test. For every resulting block $A$ containing
$i$, split $x_{i\rho}=y_\rho+(x_{i\rho}-y_\rho)$.
On restriction the second summand contributes
only when a normal derivative hits it once.
Indeed for $j\in A$ the derivative in axis
$\lambda$ is
$$
  d^A_{j,\lambda}(x_{i\rho}-y_\rho)
      =\mathbf 1_{\lambda=\rho}
              \left(\mathbf 1_{i=j}-\frac{m_j}{m_A}\right).
$$
Here $\mathbf 1$ is the indicator of the
displayed equality. Further derivatives
give zero. Hence these latter terms have
degree at most $w_A$. Normal derivatives
kill $y_\rho$. The first summand, summed over
$i\in A$, gives exactly $R_{D_\sigma}(F_A)$
on the test multiplied on the diagonal by
$y_\rho$. It cancels the first item above by
Ward (3) **as coefficients**. This uses the
same test inside each output field, so also
cancels the profile derivatives of the
multiplier there. The exchanged expressions
obey the same calculation.

It remains to subtract the individual spin
actions $T$ on the labels $\Sigma_{\rho\sigma}F_i$
lifted in $U$. These are singleton terms.
By Outer §4 and Fields (1) the net singleton
output vanishes by detection. This proves (1).
Translation of the full configuration alone
would not give the one-unit improvement in the
degree in (1). Here it comes from the derivative
on the root profile or on $x_{i\rho}-y_\rho$.

## 3. Composition of local changes

We give the rules for using (1) after earlier
finite corrections. Before applying $T$ take
linear combinations of lists modulo simultaneous
graded permutation of the slots and the matching
permutation of the test variables, transporting
their multiplicities too. Integrate an identity
slot in its own variable and omit it, with the
empty list allowed. These are relations of $T$.
We impose no separated null relation or relation
moving a profile derivative out of a field on
this list space. Ordering blocks by least position
or moving one chosen output to the front therefore
gives the same list with the corresponding graded
sign. A family $Z$ of corrections
takes a nonempty ordered sublist to a local
output of degree at most $w_A$, in $U$ or
the identity, of the total parity, with the
multiplicity $m_A$. Take identity on singletons,
and zero on larger blocks with any numerical
input. Require graded permutation covariance
and compatibility with increases of the
assigned tops. It acts on lists by
$$
    \widehat Z v
       =\sum_{\substack{\pi\\\mathrm{partitions\ of}\ I}}
          \epsilon_\pi
        \Big(\prod_{\substack{A\in\pi\\\mathrm{blocks}}} Z(F_A)\Big)
                                                   (\Phi).           \tag{2}
$$
This notation gives new lists with their
tests, before applying $T$. Use Orders (4)
for the order, signs and numerical integrations.
All constructions allow any positive integer
multiplicities on the input. An ordinary
original list has all multiplicities one.
The data on other multiplicities are used to
compose derivatives, without a change of
the original $T$.

For two such changes $\widehat Z,\widehat Y$
the composite $\widehat Z\widehat Y$ again
has form (2). For its output on a block $A$,
partition $A$ first into the blocks acted on
by $Y$, then apply the single output of $Z$
on that list. An inner numerical output can
only stand alone. Indeed a final partition
and its internal partitions determine the two
successive partitions uniquely. The signs
factor by addition of parities. By Orders (2)
the normal derivatives lift to normal derivatives
of the final block. If $l_B$ derivatives have
been spent on each first block $B$, the top
available after the second merger is at most
$$
        4+\sum_{\substack{B\\\mathrm{first\ blocks\ of}\ A}}
                       (w_B-l_B-4)
          =w_A-\sum_{\substack{B\\\mathrm{first\ blocks\ of}\ A}} l_B .
$$
A singleton numerical output uses just the
first bound on its own block. Thus composition
respects the degree and all the original
diagonal supports. A two-sided inverse exists.
In the composite one-block coefficient at size
$n>1$ the two unknown coefficients of size $n$
enter additively with all other terms fixed by
smaller sizes. Recursion gives left and right
inverses, which agree by associativity.
Equivalently on each fixed length a change
minus the identity strictly lowers the length.
A correction on disjoint groups factors over
them since no common diagonal crosses the gap.

Denote the action with **one** chosen output
of a collection $B$ on a subset and all other
positions unchanged by $\widehat B^{\,\prime}$,
with the sign convention of (1). Here $B$
vanishes on singletons. This operation is
the derivative of (2) for the family with
coefficients $tB$ on nonsingletons at $t=0$.
Consequently
$\widehat Z^{-1}\widehat B^{\,\prime}\widehat Z$
is of the same one-output kind. This follows
by differentiating the corresponding composite
at the identity. Also
$$
           \widehat Z^{-1} A_X\widehat Z-A_X
$$
has this kind. Indeed conjugating (2) by
an ordinary rotation gives another correction
by the chain rule, since the weighted diagonal
and the normal directions are rotation covariant
and a numerical integral is invariant under
rotation of its common position. Differentiate
$\widehat Z^{-1}u\widehat Z u^{-1}$ at the
identity. This proves the assertion even for
scalar blocks and spin actions mixing tops.
The conjugation involves only finite matrices
on the jets for every fixed list of tops.

## 4. The identity after an arbitrary change

The original $B_X$ in (1) has the required
graded symmetry by permuting the input in
(1) and using the uniqueness of Ward §1.
That proof also gives compatibility with
raising tops. For an identity slot its own
orbital test integrates to zero and its spin
action is zero. Enclose only the other positions
after integrating that slot, by conservation.
Terms of (1) on sets containing that identity
may therefore be taken zero.

For $T'=T\widehat Z$, (1) reads
$$
 \begin{aligned}
    \mathsf M_X T'(v)-T'(A_Xv)
      &=T'(\widehat B'{}^{\,\prime}_X v),\\
    \widehat B'{}^{\,\prime}_X
      &=\widehat Z^{-1}
           (A_X+\widehat B_X^{\,\prime})\widehat Z-A_X .             \tag{3}
 \end{aligned}
$$
In this formula $B'_X$ denotes the new coefficient
family and its hatted derivative denotes one
chosen output. It has the same bound and
normal directions. One may use the original
enclosing stress since every changed interior
term has support inside the same plateau.
The calculation is in all exterior pairings
and also works after changing products in an
exterior region separated from it. The case
of zero surviving positions has zero angular
flux. No cancellation at infinity has yet
been used in §§2–4 beyond the single-field
identification.

In particular for each $n$ the first
nonvanishing angular difference, when all
smaller orders have been removed for every
multiplicity, is a **single** local output
on the full diagonal at size $n$. The next
step has to show that this difference can
actually be removed, with reflection and
factorization preserved.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
