# Exact translations and supersymmetry on every completed polynomial product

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

* [Outer §§1–4](overlap_full_action_outer_dec26.md)
  **f6e016a76ac6be44a09e20404bb25294e8abe6dc**.
* [Flux (1)–(6)](overlap_full_action_flux_dec26.md)
  **9316e4b64ba9e0dbcae94c8efed73b8657c4bad3**.
* [Fields §§1–4](overlap_full_action_fields_dec26.md)
  **ba569a56e10b303433ddcf7913b4a5b994c8d2b9**.
* [Contacts §§1–4](overlap_full_action_contacts_dec26.md)
  **8bfeb1bac0f827d795692e19a75b7237e6197959**.
* [Orders §§1–4](overlap_full_action_orders_dec26.md)
  **5abf7d1955d0baebcec3ca7903501f2fb9090f2a**.
* [Equations §§1–4, (1)–(18a)](overlap_schedule_field_equations_dec26.md)
  **674823e519b703f01a1f50f78ac91f3258a65b38**.
* [Symmetry §§1–2, Theorems 1–4](overlap_schedule_symmetry_dec26.md)
  **3d37f7dc1b91786a7556e9a66f32785911267f97**.
* [Translations §§1–4, (1), (5), (9)–(10)](overlap_schedule_translations_dec26.md)
  **5f988c639db34254db83b538ce41e709b3d2a66e**.
* [Algebra (5), (15)–(18), (39)](overlap_supercharge_algebra_dec25.md)
  **5d6e73239bb2937d3225e85794f27910c7446791**.
* [Charges §§1–2, (5)–(8)](overlap_physical_charges_dec25.md)
  **3748d6370edb846beba2f360eb611057151418b2**.

## 1. Reading a plateau in the contact coefficients

Use Outer §§1–4 with all its hypotheses. In particular
use the common selection with vacuum energy density
zero in the massless SU(2) adjoint Majorana overlap,
four-axis antiperiodic spin and periodic gauge links
in the trivial center background. Keep the original
vacuum, including all saturations. Fix the microscopic
limit at each period before the selected period limit.
Keep the products $T$ with the scalar prescription of
Translations (5), including separate polynomial and
profile-derivative coordinates.

Let $I$ be an ordered finite list of centered field
labels $F_i$ of total tops $\Delta_i$ on a compact
smooth joint test $\Phi$. Write $E=T(F_I)(\Phi)$.
An identity label is integrated separately. An
equality of insertions means equality after applying
the expectation $\omega$ beside any fixed exterior
$W$ with the margins of Contacts §1, including for
every intermediate enclosing profile used in it.
All coincidences internal to either side are allowed.
Observations there may occur in the exterior only.
Use the nested representatives $U$ of Orders §2.

For a nonempty subset $A$ of the positions let
$$
     w_A=4+\sum_{\substack{i\in A\\\mathrm{labels}}}(\Delta_i-4).
$$
Use the normal derivatives $d^A$ and common
derivatives $D_A$ of Orders (1), with arbitrary
positive integer multiplicities $m_i$. Write $y$
for the weighted common coordinate of $A$, i.e.
the weighted mean with weights $m_i/m_A$. Here
$m_A$ is the sum of the multiplicities on $A$.
A local output on $A$ means one centered field
in $U$ or an identity, evaluated on the normal
derivatives of the input restricted to the
diagonal of $A$. Its degree bound counts the
top of the output plus the normal order, with
top zero on the identity. Include that field
in the completed product with $F_{I\setminus A}$
or integrate that numerical slot. Use that
order, with $\epsilon(A,I\setminus A)$ the sign
from moving $A$ to the front, preserving the
two internal orders.

The following uniqueness will be useful. Suppose
a rule is a sum of such local outputs over all
nonempty $A$, with fixed finite degree bounds,
depending only on the incident list, with the
indicated signs and unchanged remaining labels.
If the sum vanishes on all lists and tests beside
all **separated local** $W$, each output vanishes.
Indeed take lists of size one first. The detecting
tests of Contacts §2 and Orders §1 determine the
single field and the number separately. On a
longer list all proper outputs vanish by induction.
The same tests on the total diagonal read off
each coefficient of the last output. This applies
also to any family of lists closed under taking
ordered sublists. Only the exterior has to be
separated in this detection argument. In
particular equality of two such rules so tested
gives their equality also beside the full $W$
above.

For $\mathsf X$ one of the two chiral fluxes
$\mathsf q_\alpha,\bar{\mathsf q}_{\dot\alpha}$
or a translation $\mathsf p_\nu$ as in Flux (2),
put $s=1/2$ for an odd flux and $s=1$ for a
translation. The position $0$ carries the
single null label giving that flux on $f$,
namely the current on the derivative of the
profile, with exactly the sign of Flux (2).
It has top $4+s$. Thus $f=1$ near $E$, with
support away from $W$, gives
$$
 \boxed{\displaystyle
  \mathsf X E=
  \sum_{\substack{\varnothing\ne A\subset I\\\mathrm{incident\ labels}}}
    \epsilon(A,I\setminus A)
           T\big(R_{\mathsf X}(F_A)\,F_{I\setminus A}\big)(\Phi),
       \qquad \deg R_{\mathsf X}(F_A)\le w_A+s .}                    \tag{1}
$$
Here the output is determined as follows. Use
Contacts (1)–(2) on $f(x_0)\Phi$ with the following
normal directions on $\{0\}\cup A$. Use the
derivatives on $A$ preserving $y$, and
$\partial_{x_0}$ with $A$ fixed. These give
all independent normal directions by taking
$x_0-y$ as the additional relative coordinate.
This is allowed by the proof of Orders §1.
Explicitly the common derivative now lifts
to $\partial_{x_0}+D_A$, and for $i\in A$
$$
      \partial_{x_i}
         =d_i^A+\frac{m_i}{m_A}
                 \big((\partial_{x_0}+D_A)-\partial_{x_0}\big).
$$
Each equality holds in each coordinate direction.
This invertible linear change after omitting
one redundant direction per axis preserves
all derivative counts, factors of the cutoff
length and the diagonal site. The dual monomial
tests now include powers of $x_0-y$. Keep only
the terms of order zero in this variable on the
right of Contacts (1). Every other term vanishes
because $f$ is constant there. This defines
$R_{\mathsf X}$. On the left the original profile
derivative has disjoint support from $E$, giving
the actual enclosing current. For nonconstant
$f$ in the local divergence identity one must
keep **all** its derivatives in the contacts,
and the differentiated current then occurs in
the completed product.

## 2. Translation including every diagonal

Write $D_\nu E=T(F_I)(D_{I,\nu}\Phi)$, where
$D_{I,\nu}$ differentiates the test by common
translation with the plus sign. We claim
$$
                   \boxed{\mathsf p_\nu E=-D_\nu E .}               \tag{2}
$$

First take a separated local exterior $W$.
Split the plateau over $E$ and $W$. By Outer
(4), and Outer §4 on each exterior field,
$$
   \omega((\mathsf p_\nu E)W)
      =-\omega(E\,\mathsf p_\nu W)
      =\omega(E D_\nu W)
      =-\omega((D_\nu E)W) .
$$
The last step is continuous translation
invariance differentiated on the joint test
in Translations §3. This includes $W=1$.

To use uniqueness in §1 we give the rule for
$D_\nu E$ itself. As in Symmetry §1, $F_i e_\nu$
denotes the label with one extra derivative
$\partial_\nu$ of its profile. This is a
coordinate operation **before** restriction.
Write $F_i e_\nu=u_i+n_i$ in $U$ plus the
separated null space at $\Delta_i+1$.
For the derivative at $i$ the singleton
output in the original order is $u_i$.
For $n_i$ move it to the front and apply
Contacts (1) with the normal coordinates of
Orders §1. It gives one local output on each
$A\ni i$ with $|A|>1$ of degree at most $w_A+1$.
The extra sign after the shuffle of §1 is
exactly the sign of bringing $i$ to the front
inside $A$, since $F_i e_\nu$ has the parity
of $F_i$. All labels outside $A$ remain
unchanged, even if they too are null. Sum
over $i\in A$ and denote this rule by
$R_{D_\nu}(F_A)$. No contacts come from the
derivative of an integrated identity.

Both sides of (2) now have the form of §1.
Therefore, coefficient by coefficient,
$$
                R_{\mathsf p_\nu}(F_A)+R_{D_\nu}(F_A)=0 .           \tag{3}
$$
This proves (2) for every permitted exterior.
In particular the assertion for a measured
observation in the exterior needs no continuous
translation of that observation. Equation (3)
allows nonzero contacts on each side separately.

## 3. Brackets of the four odd fluxes

Use the normalization $a>0$ and the spin matrices
$t^\nu_{\alpha\dot\beta}=(\gamma_\nu\mathsf C^{-1})_{\alpha\dot\beta}$
of Flux (6) and Charges. Here $\alpha,\beta$ and
$\dot\alpha,\dot\beta$ denote the chiral components,
$\mathsf C$ is the charge-conjugation matrix in
those conventions. With braces denoting the sum
of both orders of the enclosing fluxes,
$$
 \boxed{\begin{aligned}
  \{\mathsf q_\alpha,\mathsf q_\beta\}E
       &=\{\bar{\mathsf q}_{\dot\alpha},\bar{\mathsf q}_{\dot\beta}\}E=0,\\
  \{\mathsf q_\alpha,\bar{\mathsf q}_{\dot\beta}\}E
       &=-a\sum_{\substack{\nu=1,\ldots,4\\\mathrm{Euclidean\ metric}}}
               t^\nu_{\alpha\dot\beta}D_\nu E .
 \end{aligned}}                                                     \tag{4}
$$
All three expressions use full products on $E$.
For example choose profiles $f_2,f,f_1$ in order
from inside out, each one near the support of
the preceding profile, starting with $E$.
The last avoids the exterior. The flux with
$f_1-f_2$ encloses just the middle current
on the derivative of $f$. Its two contributions
in the mixed case, suppressing spin components
and the Euclidean metric contractions of Flux (2),
are
$$
     \bar J(\partial f_1)J(\partial f)E
                   +J(\partial f)\bar J(\partial f_2)E .
$$
The minus sign on $f_2$ has cancelled the sign
of the two odd currents. No enclosed label
has been crossed. Outer §4 identifies this
action on the middle current in the presence
of all the other insertions. By Algebra (17)
it gives $a$ times the indicated contraction
of the stress and the two improvements
$\mathcal C^1/2+\varsigma\mathcal C^3/4$
of Algebra (5), where $\varsigma$ is its
orientation sign. The improvements pair with
a symmetric Hessian of $f$ through antisymmetric
indices and give zero. The remaining flux is
(2). Algebra (15) gives the corresponding pure
improvement for equal chiralities and its
reflection gives the other. This proves (4).

Translation commutes with each odd flux in these
pairings. Indeed with the translation as outer
operation use (2) on the middle current times
$E$. Subtract its action on $E$ alone, enclosed
inside that current. The remaining current has
the derivative of $\partial_\nu f$ as profile
in Flux (2), and $\partial_\nu f$ vanishes near
all other supports. Conservation kills it.
Translations commute with each other by (2).

In any composition one can first replace the
inner flux by (1), taking the outer current
as an additional exterior field. Apply (1)
again on each remaining product. Every support
is contained in the original supports before
the collapse. When a numerical slot has been
integrated it is absent from the second action.
One can take the multiplicity of a merged label
to be the sum of the original multiplicities,
as in Orders (2). This gives the same compositions
as (4) with all their contact terms.

## 4. The one-block supersymmetry identities

Here is the coefficient form of (4). Write
$\mathsf X,\mathsf Y$ for any two of the odd
fluxes. For nonempty $A$ set
$$
 \begin{aligned}
 K_{\mathsf X\mathsf Y}(F_A)
   =\sum_{\substack{\varnothing\ne B\subset A\\\mathrm{incident\ labels}}}
      \epsilon(B,A\setminus B)\,
          R_{\mathsf X}\big(R_{\mathsf Y}(F_B),F_{A\setminus B}\big).
 \end{aligned}
$$
Use zero for a numerical inner output. The
outer rule in this formula acts on its entire
displayed list, with the first entry a merged
position. If $B=A$ it acts on one field.
The composed normal derivatives use Orders (2).
The top plus derivative order is at most $w_A+1$,
since the two increases are $1/2$ each. For all
ordered lists, including null inputs,
$$
  \boxed{\displaystyle
     K_{\mathsf X\mathsf Y}(F_A)+K_{\mathsf Y\mathsf X}(F_A)
        =
    \begin{cases}
       0 &\text{for equal chirality},\\
       a\displaystyle\sum_{\substack{\nu=1,\ldots,4\\
                                \mathrm{Euclidean\ metric}}}
             t^\nu_{\alpha\dot\beta}R_{\mathsf p_\nu}(F_A)
                                 &\text{for the mixed pair of (4)} .
    \end{cases}}                                                   \tag{5}
$$
This is an equality in the normal derivative
coefficients of $U$ and of the identity.
To prove it expand the two actions in (4).
Suppose first that the incident sets $B,C$
are disjoint, with $\mathsf Y$ acting on $B$
and $\mathsf X$ acting on $C$. Write $b,c$
for the parities of the original lists on
these sets, and put the final outputs in order
$C,B$ before the other factors. Relative to
the shuffle of the original positions to
$C,B,\text{rest}$, acting first on $B$ costs
the sign
$$
                 (-1)^{bc+c(b+1)}=(-1)^c .
$$
Acting first on $C$ costs the sign
$$
               (-1)^{b(c+1)+(b+1)(c+1)}=(-1)^{c+1}.
$$
The signs also apply to a numerical output,
since then its parity after the action is
zero. Thus these terms cancel. The remaining
terms use the inner output in the outer action.
The signs factor into the shuffle of $A$ to
the front and the internal sign displayed in
$K$. This leaves two single-output rules on
the left of (4) and, by (3), the indicated
rule on the right. The detection in §1 proves
(5).

The one-label case gives the normalized action
of Fields (1) and Symmetry (5). Indeed (1)
with a singleton has no normal derivative
and Outer §4 identifies the field, with zero
number. At larger cardinalities (5) includes
both the action on earlier contacts and all
direct higher contacts. Together with Orders
(5) it distinguishes constant plateaux from
independent local divergence profiles. It
does not set all higher contacts to zero,
identify arbitrary original unsmeared
microscopic currents, or address nontrivial
center backgrounds.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
