# Simultaneous local equations and equality of the contact coefficients in every order

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E10.2, E11, E12.2, E13.2, E14.2, E15.2 and E16.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **be3af37076c8dea55c7fe2ef6dc6b8e6380e25fe**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use Proposition 118.6 and Lemma 118.7 on pp. 954–955
and (126.22)–(126.25) on pp. 1038–1040. In the donor
the different sites in (126.22) have a separation.
The estimates at coincident positions below use
the adjoint extension in Products, with all its
hypotheses.

* [Contacts §§1–4](overlap_full_action_contacts_dec26.md)
  **8bfeb1bac0f827d795692e19a75b7237e6197959**.
* [Projection §§1–4](overlap_full_action_projection_dec26.md)
  **477ac56aa43fbedf84ab6a8dc4b367103c7b766b**.
* [Rows §§1–4](overlap_full_action_rows_dec26.md)
  **7806c08a6dffa6b42b490cb3f493af8e09f7590b**.
* [Averaging §§1–4](overlap_full_action_averaging_dec26.md)
  **e10906b305aa1300233302096970da6d07cef745**.
* [Equations §§1–4, (1)–(18a)](overlap_schedule_field_equations_dec26.md)
  **674823e519b703f01a1f50f78ac91f3258a65b38**.
* [Products (1)–(10)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Reflection §5](overlap_schedule_reflection_dec26.md)
  **beb174559c379ad9e4ffc9b8e89671e49aeee1ba**.
* [Translations §§1–3](overlap_schedule_translations_dec26.md)
  **5f988c639db34254db83b538ce41e709b3d2a66e**.
* [Limits §§1–4, (1)–(8)](overlap_schedule_limits_dec26.md)
  **6cb1cb6755310124994ad9b99596bf95b2c66336**.
* [Short §1 and Theorems 1, 3](overlap_schedule_short_distance_dec26.md)
  **405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2**.

## 1. Normal derivatives for a partition

Use the products $T$ and $\omega$ of Contacts §1,
including all their hypotheses and exterior margins.
The result below concerns the physical polynomial
hierarchy on this one prescription. In particular
it includes the divergences of any number of currents
or stress tensors that vanish on separated words.
The equations are used on **completed** products.

For clarity about the choice of coordinates,
take positive integer multiplicities $m_i$ for
the positions $x_i$ of a list $I$, initially
all one. For a nonempty set $A\subset I$ put
$m_A=\sum_{i\in A,\ \mathrm{positions}}m_i$.
Consider the derivative in one coordinate direction
$\nu$ of a common translation and the derivatives
in the directions preserving the weighted common
point of $A$,
$$
     D_{A,\nu}=\sum_{\substack{i\in A\\\mathrm{positions}}}
                        \partial_{x_i^\nu},\qquad
     d^A_{i,\nu}=\partial_{x_i^\nu}
                     -\frac{m_i}{m_A} D_{A,\nu}.                   \tag{1}
$$
They act before restriction to the diagonal.
The latter directions have just the relations
$\sum_{i\in A,\ \mathrm{positions}}d^A_{i,\nu}=0$
in degree one. Indeed the vectors of displacements
with weighted sum zero form a complement to common
translations. On each axis the displayed projection
to this complement has kernel the common translation.
Choose any basis there for calculation, or work
with polynomials in the $d^A$ modulo the indicated
relations. These are ordinary derivatives in
linear coordinates. We use no change to a field
or its normalization.

The proof of Contacts (1)–(2) works with these
normal derivatives and a common tangential
derivative. To verify this, keep the lattice
addresses in the input exactly as before.
In Projection §3 replace the split there by
$\partial_{x_i^\nu}=d^A_{i,\nu}+(m_i/m_A)D_{A,\nu}$.
It is an invertible change of polynomial
coordinates after deleting one redundant
normal direction per axis. The derivative
order is unchanged, and each normal derivative
still carries one $a_N$ on the cutoff lift and
costs at most $C/\rho_s$ in the joint norm at
level $s$. All these derivatives act on the
**same** original site when taking the
diagonal. In particular the weighted common
coordinate is not used to round or interpolate
a microscopic address. The new single test
on the diagonal has the original total spin
transition. For (3) of Contacts isolate each
normal jet by a divided monomial in dual normal
coordinates times a cutoff equal to one near
zero, with a test of the common coordinate.
Its support can again be as close to the
diagonal as needed. The scalar integrals of
positive tangential derivatives are zero.
This verifies every use of the choice of
normal coordinates in that proof. Denote the
resulting contact for a centered null first
input $n$ and the list $F$ by $C(n;F)$, with
a nonempty list required and with the
weights $m_i$ understood.

Here is why the choice in (1) is useful.
Give a collapsed set $B$ the multiplicity
$m_B$. In taking normal derivatives on a
later collapse of a collection of such sets
with union $A$, the new normal direction
at $B$ and an old direction internal to $B$
lift to
$$
 \begin{aligned}
   D_{B,\nu}-\frac{m_B}{m_A}D_{A,\nu}
       &=\sum_{\substack{i\in B\\\mathrm{positions}}} d^A_{i,\nu},\\
   d^B_{i,\nu}
       &=d^A_{i,\nu}-\frac{m_i}{m_B}
               \sum_{\substack{j\in B\\\mathrm{positions}}}d^A_{j,\nu}.
 \end{aligned}                                                     \tag{2}
$$
The first equality uses the chain rule on the
previous diagonal restriction. Thus any
composition of normal derivatives remains
normal at the final diagonal, and its order
is the sum of the orders. The total derivatives
inside a field vector stay inside its designated
slot. No new projection of a derivative of
a previously chosen representative is needed.

## 2. The simultaneous identity

In the coordinates of Short §1 let $\mathcal N$
denote the separated null space at each top.
Fix nested complements $U$ to these spaces in
both parities. To do so, embed the lower spaces
using the exact reference changes of that section
and choose a basis of the quotient one new
dimension at a time, lifting each new vector at
its own top. In fact a lower vector is in the
larger kernel exactly when it is in its old
kernel, since the defining tests are the same.
The lift can respect charge and the finite group
of signed axes with their conjugations, by
averaging a splitting over that group at each
step, keeping its value on lower vectors. In
using $T$ one always expands in the original
individual columns and their profile derivatives
as in Contacts §1. This preserves the prescription
on lower labels. The spaces $U$ here are
complements in the enlarged field coordinates,
distinct from the off-shell derivative
representatives used in Limits.

Center all field labels. An identity input
integrates its own position and only occurs
as a singleton, whether initially present or
created as a number. Take a finite ordered
list of labels $F_i$ in these coordinates
with total tops $\Delta_i$. There are
multilinear local maps $U_A$ on every
nonempty sublist, as follows.

* A singleton returns the component in $U$
  in the splitting by $\mathcal N$. An
  original numerical input is unchanged.
* For $|A|>1$, $U_A$ vanishes on lists of
  representatives in $U$, and on lists with
  a numerical input. Its values have the
  form of Contacts (2), with (1) for the
  normal derivatives, centered field output
  in $U$ or an identity output, and
  $$
     \text{output top}+\text{normal order}\ \le\
       w_A=4+\sum_{\substack{i\in A\\\mathrm{labels}}}
                                                (\Delta_i-4).       \tag{3}
  $$
  The identity has top zero.
* For a single null input and all the others
  in $U$, $U_A$ is exactly the contact in
  §1 with the sign of bringing that input
  to the front.

For every joint test and every permitted
exterior $W$,
$$
 \boxed{\displaystyle
     \omega\big(T(F_I)(\Phi)W\big)=
        \sum_{\substack{\pi\\\mathrm{partitions\ of}\ I}}
        \epsilon_\pi\,\omega\Big(
          T\Big(\prod_{\substack{A\in\pi\\\mathrm{blocks}}}
                       U_A(F_A)\Big)(\Phi)W\Big).}                  \tag{4}
$$
Order the blocks by their least position and
keep the original order inside each block.
$\epsilon_\pi$ is the sign of the resulting
permutation of odd inputs. Every numerical
output integrates its own common position.
Each surviving field on a block carries
all its specified profile derivatives in
the completed product on the right.

The maps are unique with the fixed
representatives and normal directions.
In particular they have graded permutation
covariance. The result holds with **any**
priority among the original null inputs.
It compares final coefficients even on the
total diagonal, beyond equality of the
original expectations.

## 3. Proof by reductions

Expand each input by the linear splitting
first, keeping every identity separately.
Choose a priority on the original positions.
For a term with null positions take the first
remaining one in this priority. Move that
label to the front with its sign and use
Contacts (1) in the normal coordinates of
§1. All unused labels participate in the
completed product. A contact picks a nonempty
subset of them to merge with that position.
The new label is in $U$ or is a numerical
factor already integrated. An untouched
label could itself be a previous field output.
To use the identity on such a term, first
apply the preceding normal derivatives and
restrictions to $\Phi$. For previously
integrated numbers carry out the integrals
as well. The result is a compact smooth
test of the remaining slots with the required
exterior margin. No variation of $W$ is made.

Each reduction decreases the number of null
inputs, with zero for a lone centered null
input. Thus it stops. A label produced by a
reduction has the parity of the merged list.
For a merger of sets $B$ with union $A$,
$$
      4+\sum_{\substack{B\\\mathrm{merged\ sets}}}
                           (w_B-4)=w_A .
$$
Subtract the normal orders already spent in
each $B$, then use (3) for the next contact
and (2) for the composed derivatives. This
proves (3) at the final block. A numerical
output terminates its block. It can be
written as an integral at the end since its
internal derivatives have no components
on any other final block.

**Counting.** Fix a final partition. Consider
in each of its blocks the paths of reductions
on that sublist ending in one output, with
the restricted priority. Any full path for
the partition restricts to such paths, since
no merge can be undone. Conversely, given
the paths on the blocks, perform the next
prescribed step in the block of the first
remaining null position. At each step its
nonempty target set is available. No selection
of other labels is required for that summand
of Contacts (1), and its coefficient uses only
the incident set. This determines the full path
uniquely. In particular no factorial occurs
from interleavings. For a singleton in $U$ the
path has length zero. A singleton initial null
has zero coefficient.

The signs also factor. Starting with a fixed
ordering, moving a merged label through a list
costs the same sign as moving all its original
members together through that list, since
parities add. Thus after bringing the final
groups into their specified order the complete
sign is $\epsilon_\pi$ times the internal
path signs. This argument also applies when
a block gives a number, since it then has
even parity. Hence the sum over paths with
this partition is its term of (4), where
$U_A$ is the sum on $A$ ending in one output.
With a single null input that sum has just
the direct merger for a nonsingleton.
This proves existence.

**Uniqueness.** Compare two such systems,
including any two priorities. By induction
in list length their terms on every proper
partition agree: each factor there is on
a smaller sublist. Thus their difference
on the one-block term pairs to zero for all
$\Phi,W$. The isolation and finite matrix
argument of Contacts §2 in the coordinates
of §1 kills all centered representatives
and numbers in this difference. A change
between centered and uncentered test
columns is triangular with the scalar
columns present. This proves uniqueness.
Permuting the ordered inputs and transporting
the directions (1) now gives graded covariance
by applying uniqueness to the transported
system. In the same way the coefficients
do not change on raising an assigned bound
$\Delta_i$ when the inputs are unchanged:
the earlier outputs still satisfy the new
bound and belong to the nested complements.
All these comparisons concern a fixed $T$.
They do not identify different bare
counterterm prescriptions.

## 4. The two-equation identity

As an explicit consequence let the ordered inputs
be centered nulls $n_1,n_2$ of parities $p_1,p_2$
and a list $F_I$ in $U$. Write $\epsilon(B,I\setminus B)$
for moving $F_B$ in front of $F_{I\setminus B}$
with original internal orders. Put
$$
 \begin{aligned}
  L_{12}(I)&= C(n_1;n_2,F_I),\\
  H_{12}(I)&=
    \sum_{\substack{\varnothing\ne B\subset I\\
                                  \mathrm{incident\ labels}}}
       \epsilon(B,I\setminus B)\,
       C\big(n_1;C(n_2;F_B),F_{I\setminus B}\big).
 \end{aligned}
$$
Use the multiplicity of the merged position,
compose by (2), and use zero for a numerical
inner output in the second line. An empty
range of summation gives zero. The isolated
one-block relation is
$$
    \boxed{\displaystyle L_{12}(I)-H_{12}(I)
           =(-1)^{p_1p_2}\big(L_{21}(I)-H_{21}(I)\big).}           \tag{5}
$$
Indeed reducing $n_1$ first gives either
$L_{12}$ or a contact on $n_1,F_B$ followed by
the complete merger with $n_2$. A merger
involving both nulls before all labels are
used cannot give one final block, since no
null then remains. With $p_B$ the parity of
$F_B$, the nested path has the sign
$$
       \epsilon(B,I\setminus B)
                 (-1)^{p_2p_B}(-1)^{p_2(p_1+p_B)}
           =\epsilon(B,I\setminus B)(-1)^{p_1p_2}.
$$
It contributes $(-1)^{p_1p_2}H_{21}$. In the
other priority move $n_2$ first through
$n_1$, giving $(-1)^{p_1p_2}L_{21}+H_{12}$.
Equality proves (5), including the scalar
part of every final output.

In particular two odd divergences give
$L_{12}+L_{21}=H_{12}+H_{21}$.
Both $L$ terms involve an equation in an
active position of a contact. Omitting them,
or applying a separated null identity directly
inside a contact, would not give (5).
The higher consistency relations are the
equalities in §3 of the one-block sums for
all priorities with any number of nulls.
No separate hypothesis about reordering
limits on a punctured diagonal is used.
These are distributional statements on the
specified common prescription. They do not
take independent sharp cutoffs to coincidence,
make a field equation vanish as an ordinary
label in a product, or identify the unsmeared
original lattice currents with the completed
products.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
