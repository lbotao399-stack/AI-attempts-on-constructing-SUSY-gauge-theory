# One numerical prescription through the three-stress Ward identities

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · overlap-adjoint-20261205 · adjoint overlap E14.2, E15.2, E16.2.
Li Botao, operator. OpenAI Codex GPT-6, 1 January 2027.
Input main bdb6868b8ef61b88968aea5968af2a8a62963ced.
This supplies a low-arity construction for [the local contact system §§5–12](../actual_E09_E11_E13_source_confluence_20261231/gap-free-polynomial-contact-systems-and-actual-plateau-obstruction.md)
(input blob e1c9b9403ffc6ab7dda8273fd07aca6b302b666f).

## 1. Claim and inputs

Work on the single selected, centered, massless $SU(2)$ adjoint Majorana overlap
law with $e=0$, periodic links, all-axis antiperiodic spin and trivial imposed
center. Keep all saturated terms and the original vacuum denominator. The cutoff
limit precedes the selected volume limit. Take as inputs the following pre-gap
results **on that same law**, including their analytic hypotheses.

* [Jets (1)–(5)](overlap_joint_stress_jets_dec27.md), including the literal
  symmetric $\Theta$, compact joint tests, the positive derivative on the
  distinguished test, the orbital term differentiating both factors,
  separated exterior detection and the order bound on local contacts.
* [Angular §1](overlap_full_action_angular_dec26.md),
  [Covariance (1),(5)](overlap_full_action_covariance_dec26.md) and
  [Transport §1](overlap_joint_stress_transport_dec27.md) on representatives.
  In particular rotations on separated singletons are ordinary and enclosing
  rigid fluxes have zero expectation. For independent columns retain the
  actual null terms of [Contacts](overlap_full_action_contacts_dec26.md).
* The low single-field identifications of [Older fields](overlap_schedule_older_fields_dec26.md),
  [Algebra (19)–(20) and Theorem 3](overlap_supercharge_algebra_dec25.md) and
  [Trace (5), Lemma 2](overlap_trace_action_dec26.md), including the **linear**
  parity of the old separated $R,\Theta$ pair. Use the common old-field
  transfer to four-space. This is a symmetry of the unconditioned selected
  expectation. No parity invariance of an individual broken vacuum is required.
* Use [Null operators (12)](overlap_schedule_null_operators_dec26.md) for
  scalar changes $Z'=e^{-u}Z$, with zero singleton. For
  $d=\partial_\xi-\partial_X$, the new number is $b-du$.
  Use the derivative convention of [Subtraction §1](overlap_gap_ward_subtraction_dec27.md)
  before restriction. Only its degree counting is used.

**Result.** There is one such scalar change for which the stress divergence
has zero numerical term against a single independent spectator through top
four and against two further stresses, in all three orders. The field part is
fixed. Terms in the proof that are zero in the global expectation need not
vanish as operators or in each sector. Before fixing the Ward operators
choose the literal symmetric stress lift
equivariant under signed axes, charge and reflected conjugation by finite
averaging, keeping the null contacts of Jets §3. The result uses no common spectral
threshold or infrared Taylor derivatives. It leaves mixed higher identities,
equation normalization at other arities and the four supercurrent equations open.

The distinction that matters here is in Covariance (5). Its inverse acts on
representatives. The preceding map onto representatives resolves nulls by
contacts. It has no inverse on all independent columns. In particular, imposing
ordinary rotations on every raw coefficient after a signed-axis change is an
extra condition. The earlier rotationally covariant polynomial lemma remains
valid on its stated domain. Below, $p,q$ denote commuting symbols of profile
derivatives on a local distribution. Products of symbols have no factorials.
We use the second-slot sign convention of the local contact system §6.

## 2. Why a transverse pair choice can obstruct the next equation

For a symmetric polarization $S$ let
$$
 v_{ab}=p_a e_b-p_b e_a,\quad R_{ab}(S)=v_{ab}^{t} S v_{ab},\quad
 R_a(S)=\sum_{b\ne a} R_{ab}(S),\quad
 W_{ab}(S)=R_{ab}(S)-\frac{R_a(S)+R_b(S)}2+\frac16\sum_i R_i(S).
$$
Here $e_a$ is a frame vector. The indexed quadratic forms in this display
are unrelated to the axial field $R$. Consider the polarized scalar
$$
 u_2(S,T;p)=\sum_{a<b}W_{ab}(S)W_{ab}(T).
$$
It has precisely the allowed order four, is real, even, exchange symmetric
and invariant under signed permutations. Both divergences vanish since
$p\cdot v_{ab}=0$ and hence $R_{ab}(p z^t+z p^t)=0$ for every $z$.
It even kills traces. On $S=1$ one has $R_{ab}=p_a^2+p_b^2$,
$R_a=2p_a^2+p^2$ and $\sum R_a=6p^2$. Thus $W_{ab}=0$.
This term extends to independent columns by projection onto the traceless
stress copy as in §4. It changes neither singletons nor separated data.

On $S=T=\operatorname{diag}(0,0,1,-1)$ and $p=(x,y,0,0)$,
$$
 W_{13}=-W_{14}=-W_{23}=W_{24}=(x^2-y^2)/2,\qquad W_{12}=W_{34}=0 .
$$
The polarizations are fixed by the rotation in the 12 plane. In the
test convention of Angular §1 the pullback on the test gives the forward
rotation of the polynomial variable after the change of integration variable.
The variation of the pair is
$$
 (-y\partial_x+x\partial_y)(x^2-y^2)^2=-8xy(x^2-y^2),
 \qquad -8\cdot1\cdot2\,(1-4)=48 .
$$
Fix the Ward operators and compare two prescriptions differing by this
pair. On two spectators the shift of the affine number is
$+\partial_{X^{(1)}}u_2-\partial_\xi u_3$.
The term with $X^{(2)}$ acts on the zero singleton. The first term is the
displayed rotation, since the retraction kills the singleton null ambiguity.
The second vanishes for **every** cubic change. Its symmetric distinguished
stress contracts an antisymmetric constant gradient and all further
derivatives of the gradient vanish on the plateau. Thus both prescriptions
solve the same two divergence equations, but at most one can solve the
three-stress equation by a cubic change alone. In particular adding this
term to the prescription below creates a nonzero obstruction. This is a
failure of unrestricted arity-by-arity choice. It does not establish a gravitational anomaly.

## 3. Solving the pair with only the lattice symmetries

Write $D_1 U=b$, $D_2 U=c$ for contraction by $p$ on the first and second
symmetric pairs, absorbing the minus from the second profile. The second
datum is the exchange of the first. The actual one-spectator right sides
are the divergences of a common two-point distribution, since the output
singleton of $X$ is centered. Hence $D_2 b=D_1 c$ by commuting derivatives.
The bound and inversion give only degrees $d=1,3,5$.

Here is a useful invariant count. Write $V$ for the four-vector space and
$\Lambda^2 V$ for two-forms. Every invariant of three two-forms under the
proper signed axes is already an ordinary proper rotation invariant and
is alternating in the first two arguments. Indeed a basis entry amounts
to three ordered edges on four axes. Even sign flips force all vertex
degrees to have the same parity. The even case gives a triangle and the
odd case gives a star, since there are no loops and the sum is six.
Each has a single orbit up to sign, even with the edges ordered. This
bounds the dimension by two. The contractions
$\operatorname{tr}(ABC)$ and $\operatorname{tr}((*A)BC)$ on skew matrices
are nonzero on a triangle and a star respectively. Transposition and
cyclicity give alternation for the first. For the second use
$\operatorname{tr}((*A)[B,C])=\operatorname{tr}(A[*B,C])$
by invariance of the Hodge star and its self-adjointness for the trace
pairing. The skew part of $BC$ is $[B,C]/2$. This proves the count.

At $d=1$ the four-index coefficient of $b_{\nu;\rho\sigma}$ has either all
four axes distinct or even counts on each axis. The first possibility is
alternating, killed by $\rho,\sigma$ symmetry. The others are the three
Kronecker pairings and the all-equal indicator, with the crossed pairings
having equal coefficients. These are symmetric in the derivative and
$\nu$ and under pair exchange, so the coefficient itself is the answer.
The all-equal indicator already lies outside the ordinary rotation ansatz.

At $d=3,5$ apply [Symmetric (3)–(5)](overlap_joint_stress_symmetric_dec27.md)
in the first slot,
$$
 U^0_{\mu\nu;\rho\sigma}
 =\frac{\partial_\mu b_{\nu;\rho\sigma}+\partial_\nu b_{\mu;\rho\sigma}
   -\partial_\mu\partial_\nu(p_\lambda b_{\lambda;\rho\sigma})/d}{d-1}.
$$
In this formula $\partial$ differentiates the symbol. Then $D_1 U^0=b$,
and $L=c-D_2U^0$ has $D_1L=0$. With the second free vector tag $\tau$
carried throughout, form
$$
 B_{a\mu b\nu;\tau}
 =\partial_a\partial_b L_{\mu\nu;\tau}
 -\partial_\mu\partial_b L_{a\nu;\tau}
 -\partial_a\partial_\nu L_{\mu b;\tau}
 +\partial_\mu\partial_\nu L_{ab;\tau}.
$$
This is symmetric in the two skew pairs. Contraction by $p_a p_b$ gives
$[d(d-1)+(d-1)+(d-1)+2]L=d(d+1)L$. For $d=5$, apply the displayed
symmetric primitive to the $\tau$ tag of $B$ at degree three. For $d=3$,
write $B_{a\mu b\nu;\tau}=p_\sigma C_{a\mu b\nu;\sigma\tau}$.
The skew part in $\sigma,\tau$ vanishes by the three-two-form count and
symmetry of the first two pairs. Thus $C$ itself works as the primitive.
Contract the resulting primitive with $p_a p_b/[d(d+1)]$ and add it
to $U^0$. Skewness preserves the first contraction and the second is now
$c$. Average under exchange of the two slots and reflected conjugation.
This proves exactness on the original symmetry type.

As an independent finite check, the dimensions and ranks on proper signed
axes are as follows. The last map takes $b$ to
$p_k(b_{j;kl}-b_{l;kj})$, with $k$ summed.

| $d$ | pair unknowns | $b$ | skew target | divergence rank | compatibility rank |
|---:|---:|---:|---:|---:|---:|
|1|3|3|0|3|0|
|3|9|10|2|8|2|
|5|28|26|4|22|4|


## 4. Fix the lower scalar terms together

Use $H(F,G)$ for the global centered two-point distribution in the prescription
at the indicated step. A polarized scalar change subtracts its coefficient
from $H$. Products themselves retain all field-valued terms.

**Separate the columns first.** In the neutral even space through four the
only nontrivial lower field is the axial vector $R$. Include its first
profile derivatives and all centered separated nulls through four. The ten
stress components are independent modulo these directions by
[Pair, Step 4, items 3–4](overlap_schedule_pair_contact_dec27.md).
For the traceless part this also follows from the independent free tensor
in Algebra (20). The scalar trace is nonzero and even under linear parity,
whereas $\partial\cdot R$ is odd. Choose a complementary space by averaging
an inner product over the actual finite symmetries, using the real form
for antilinear reflection. Concretely split first the undifferentiated top
modulo lower fields on derivative tests. The image of the null space can be
lifted by a linear section there, and the image of the stresses is disjoint
from it. Any kernel of the top projection uses lower fields and their
derivatives. Thus the prescriptions below specify one linear array on the
independent columns. A declared derivative always acts on its own test.
No inverse to the quotient of products is used.


**Axial and null pairs.** At a nonzero displacement along axis four, proper
rotations and the linear parity of Trace give the stabilizer $O(3)$. An axial
time component is a pseudoscalar and an axial spatial component a pseudovector.
The ordinary symmetric tensor has only scalars, a polar vector and a spin-two
tensor. No invariant pairing exists. For distributions on annuli average
the angular test at fixed radius. Thus $H(R,\Theta)$ is supported on the
diagonal. Translation invariance and finite distribution order make it a
polynomial in the relative derivative.

Crucially, support alone gives **no** bound of three on the whole polynomial.
Subtract only its degrees through three. The rest has zero stress divergence
since that divergence has order at most four by Jets, and every surviving
term would give degree at least five. In $H(\partial R,\Theta)$ use the
derivative of this same prescription, so the remainder has degrees at least
five. Set $H(n,\Theta)=0$ for each centered null $n$ through top four. This
costs at most its top by Contacts (1)–(2), since any positive singleton
output has zero expectation. This also specifies the differences between
independent derivative columns and derivatives on tests. A relation involving
only $R$ and its first derivatives would already be zero by Pair item 3.
Terms with incompatible charge or parity vanish. We will use only the low
degrees killed here, even if higher transverse terms are present.

**Other pairs.** For a complementary single spectator the constant and
antisymmetric linear parts of its numerical stress divergence vanish.
Indeed the enclosing translation and angular fluxes have zero expectation,
the field outputs are centered, and a symmetric stress kills the constant
antisymmetric gradient on the plateau. Solve degree one by the symmetric
coefficient itself and degrees at least two by the primitive of §3 in
the stress slot. For a spectator of top $\Delta$, these lower the order
from at most $\Delta+1$ to at most $\Delta$. Use the transposed assignment
in the opposite order. Solve the stress pair by §3. We have now arranged
$$
   H(\Theta_{\mu\nu},F)(\partial_\mu f,g)=0
       \quad\text{for every spectator through four,}
$$
including the sum on $\mu$. This step is on literal independent inputs,
before any reuse as an output.

**Fix the transverse freedom.** Write $H$ temporarily for the completed
stress pair alone. On a two-slot expectation, Covariance (5) gives
$H=H^\circ+P$ with $P$ a local polynomial of degree at most four.
Indeed on singleton representatives the first slot and second slot are the
same stress classes, a null replacement uses Contacts, and the only merged
positive-top fields have zero mean. The changes just made have the same order.
$H^\circ$ is ordinarily rotation covariant. Apply the normalized Haar
projection $\Pi$ on this pair. Subtract
$$
                  H-\Pi H=P-\Pi P .
$$
It is a local, exchange-symmetric term of allowed degree. **Both** divergences
vanish on it because the completed $H$ is already transverse and rotation
intertwines the divergences. This operation does not require that the
original $b$ be an ordinary rotation tensor. Projecting the first primitive
itself would generally change its divergence. Reflection normalizes the
rotation group, and the retraction at the start of this section extends
the subtraction by zero on the other independent pairs. No averaging of
the law on several disjoint regions has been used. The result removes,
in particular, the obstruction in §2.

## 5. Derive the three-stress data after this same pair choice

The residual numbers with two spectators are local of degree at most five.
Write $C_{a\nu;b\tau}$ and $E_{ac\nu;b\tau}$ for the field coefficients of
the first and second test derivatives in Jets (2), with the latter symmetric
in $a,c$ and the mixed monomial shared between its two occurrences.
Taking $F=\Theta_{b\tau}$ on $g$, the full one-spectator field action is
$$
 -\Theta_{b\tau}(\partial_\nu(fg))+
 C_{a\nu;b\tau}(g\partial_a f)+E_{ac\nu;b\tau}(g\partial_a\partial_c f).
$$
There is no normal derivative for one spectator. $C$ has top at most four,
$E$ at most three and hence only the neutral axial field $R$. There is no
positive output for three derivatives. This uses the original neutral charge
and the lower spectrum. The numbers on this pair already vanish.

**Rigid tests.** For a translation the two singleton terms give the common
derivative of the pair. For an antisymmetric affine profile the terms
with $E$ vanish, and Jets (5) gives, modulo centered nulls,
$$
 C_{a\nu;b\tau}-C_{\nu a;b\tau}
 =\delta_{ab}\Theta_{\nu\tau}-\delta_{\nu b}\Theta_{a\tau}
  +\delta_{a\tau}\Theta_{b\nu}-\delta_{\nu\tau}\Theta_{ba}.
$$
Thus the two singleton terms give the ordinary orbital plus spin action
on the completed pair, zero by §4. The null terms pair to zero by the
same choice. A field term incident to both spectators has zero singleton
mean. The enclosing rigid flux of the whole product has zero expectation
by [Outer (4)](overlap_full_action_outer_dec26.md). This proves vanishing
of the constant and antisymmetric linear jets of each residual. It uses
the completed pair including its internal diagonal.

**Double divergence beside an exterior.** Apply the two divergences to a
stress pair in both orders beside an arbitrary separated local exterior.
Use $p,q$ on the two profiles and $K=p+q$ for a derivative of their
product. All following relations of single fields are initially at
separation from that exterior. The orbital difference is
$$
 \begin{aligned}
 -K_\nu q_b\Theta_{b\tau}+K_\tau p_a\Theta_{a\nu}
 &=-p_\nu q_b\Theta_{b\tau}-q_\nu q_b\Theta_{b\tau}
   +q_\tau p_a\Theta_{a\nu}+p_\tau p_a\Theta_{a\nu}\\
 &=-p_\nu q_b\Theta_{b\tau}+q_\nu p_a\Theta_{a\tau}
   +q_\tau p_a\Theta_{a\nu}-p_\tau q_b\Theta_{b\nu}.
 \end{aligned}
$$
The second equality uses $K_b\Theta_{b\tau}=K_a\Theta_{a\nu}=0$ by
conservation on the product test. Collect the coefficient
$$
 G_{a\nu;b\tau}=C_{a\nu;b\tau}-C_{b\tau;a\nu}
 -\delta_{a\nu}\Theta_{b\tau}+\delta_{b\nu}\Theta_{a\tau}
 +\delta_{b\tau}\Theta_{a\nu}-\delta_{a\tau}\Theta_{b\nu}.
$$
It is odd under pair exchange and symmetric within both pairs modulo
centered nulls. Indeed subtracting the $a,\nu$ swap of the last four
terms gives
$\delta_{b\nu}\Theta_{a\tau}-\delta_{ba}\Theta_{\nu\tau}
-\delta_{a\tau}\Theta_{b\nu}+\delta_{\nu\tau}\Theta_{ba}$,
the negative of the spin difference above. The exact comparison is
$$
 0=p_a q_b G_{a\nu;b\tau}
    +p_a p_c q_b E_{ac\nu;b\tau}
    -q_b q_c p_a E_{bc\tau;a\nu}.
$$
Take $q=K-p$ and read the relative degree two. This can be done on
compact joint tests $e^{p\cdot(x-y)}\chi(x-y)g(y)$ with $\chi=1$ near
zero and $g$ arbitrary inside the separated region. Thus $K$ still
differentiates $g$, and one gets
$$
 0=-p_a p_b G_{a\nu;b\tau}
   +p_a p_c K_b E_{ac\nu;b\tau}
   +2p_a p_b K_c E_{bc\tau;a\nu}.
$$
The last two terms are first derivatives of $R$ on the common test
(with a minus when moved onto the field). Detection gives
$G_{a\nu;b\tau}=-G_{b\nu;a\tau}$ modulo centered nulls and $\partial R$.
Symmetry in the first two positions and this antisymmetry imply
$$
 G_{a\nu;b\tau}=G_{\nu a;b\tau}=-G_{ba;\nu\tau}
 =-G_{ab;\nu\tau}=G_{\nu b;a\tau}
 =G_{b\nu;a\tau}=-G_{a\nu;b\tau}
$$
in that quotient. Consequently every component of $G$ belongs to the
sum of those two subspaces.

**Return to the internal diagonal.** Now compare the two divergences of
the actual three-stress expectation, with third slot $\Theta$.
Terms where the first variation acts on the third slot pair a top at
most four field (possibly on a differentiated test) with the remaining
stress divergence. They vanish by the simultaneous transverse choice
in §4. Terms merging both spectators to a positive field have zero mean.
The terms where the first acts on the second are exactly the preceding
difference paired with the third. Conservation in the orbital calculation
now holds by transversality of $H(\Theta,\Theta)$ on the entire diagonal.

The $G$ term contributes only degrees at least $2+5=7$ since the null
pairs vanish and $H(\partial R,\Theta)$ has no degree below five.
The $E$ terms contribute only degrees at least $3+4=7$. These are local
polynomials, with the third momentum $-K$. But the difference of the
two contracted residual numbers has degree at most $5+1=6$. Equality
of distributions forces both sides to vanish, degree by degree.
This proves the required $D_i b_j=D_j b_i$ for each pair. Dropping a
null or a separated-zero pair inside a product without §4 would not
justify this conclusion.


## 6. Solve the last simultaneous equation on proper signed axes

Use the grading and modules of the [local contact system §§9–11](../actual_E09_E11_E13_source_confluence_20261231/gap-free-polynomial-contact-systems-and-actual-plateau-obstruction.md).
The following detail is necessary because the three-slot data, unlike the
normalized lower stress pair, are only known to have signed-axis symmetry.

Solve in the two independent variables $p,q$ successively by the symmetric
primitive, treating degree one separately. Each correction preserves the
previous equation because the previous contraction commutes with the
primitive and the difference is tangent by §5. It also preserves the next
constant and affine conditions since a symmetric divergence has these
properties. Average under exchange of the two solved slots and the proper
signed axes. The residual in the last slot is tangent in each of the first
two. Each tangent symmetric slot requires degree at least two in its own
variable by Symmetric (5). Full inversion is a proper signed permutation,
so only odd degrees occur. The only possible remainder has degree five.

Here $S=\mathbb C[p]$, $L$ is the symmetric tangent module,
$T$ the cokernel of symmetric divergence with target $S\otimes V$,
and $k=S/(p)$. Write $K=L(p)\otimes_{\mathbb C}L(q)$, $A$ for the free
module on the two symmetric pairs, and $I=(p+q)$ as in §11 of that source.
In the next displays $K$ denotes this module, no longer a profile derivative.
The potential obstruction from taking the last divergence at $r=-p-q$
comes from
$$
 W=\ker(K/IK\longrightarrow A/IA).
$$
For clarity, the degree and representation needed from the graded
calculation are as follows. The balanced tensor at $q=-p$ and the two
free presentations of §10 give $W=\operatorname{Tor}_2^S(T,L)(1)$.
The shifts are $M(1)_d=M_{d+1}$. The only components of $T$ are $V$ at
zero and $\Lambda^2 V$ at one, its socle. The Koszul resolution and the
same two presentations give
$$
 \operatorname{Tor}_3(k,L)=0,\qquad
 \operatorname{Tor}_2(k,L)=\operatorname{Tor}_4(k,T)(1)
       =\Lambda^2 V\otimes\Lambda^4 V\quad\text{in degree four}.
$$
Indeed the first group reduces to $\operatorname{Tor}_5(k,T)(1)$ and
the last Koszul differential tests precisely the socle. In
$0\to k(-1)\otimes\Lambda^2 V\to T\to k\otimes V\to0$
the outer terms for the degree-five part of $\operatorname{Tor}_2(T,L)$
are therefore zero on the left in homological degree three and on the
right in homological degree two. The middle map gives an equivariant
isomorphism. Since $K$ starts at degree four, this proves
$$
 W=W_4,\qquad W_4\simeq\Lambda^2 V\otimes\Lambda^2 V\otimes\Lambda^4 V
$$
as rotation representations. No choice of exchange sign on this last
description is made.

Tensor $K$ with the last cokernel $T_r$ over $\mathbb C[p,q]$.
The residual class maps to zero for $A$ by the rigid jets in §5.
Projecting to $(K/IK)\otimes V$ gives zero since $W_5=0$.
By right exactness applied to the degree-one part of $T_r$, it lifts to
$(K/IK)_4\otimes\Lambda^2 V$. For $A$ the corresponding inclusion is
injective by freeness, so this lift belongs to $W_4\otimes\Lambda^2 V$.
Average the lift over the finite signed group and the first exchange,
which commute and preserve the class.

Since $\Lambda^4 V$ is trivial for proper rotations, §3 now implies that
this lift is **already** rotation invariant. To test exchange use the
actual inclusion $W_4\subset L_2\otimes L_2$, on which exchange just
swaps the factors. In the two spin labels,
$L_2=(2,0)\oplus(0,2)\oplus(1,1)\oplus(0,0)$ by the surjection
$\operatorname{Sym}^2 V\otimes\operatorname{Sym}^2 V
\to V\otimes\operatorname{Sym}^3 V$ of §3.
No two distinct summands couple to $(1,0)$ or $(0,1)$, and coupling
equal summands to either requires antisymmetric exchange. Hence
$\operatorname{Sym}^2 L_2$ has no copy of $\Lambda^2 V$.
The averaged lift is zero. This proves existence of a degree-four
last correction in $K\otimes\operatorname{Sym}^2 V$ by the cokernel
definition. It can be computed by ordinary linear elimination on those
degree-four monomials. Average the common answer under all three slots,
proper signed axes and reflected conjugation. All three equations survive.

Use this cubic coefficient together with the pair coefficients in **one**
$u$. Extend the cubic by the same independent stress projection from §4.
It does not act on pairs. The scalar change has unit constant and fixes
every singleton. Its inverse is obtained by changing the sign in the
exponential. The original disjoint-subset and support rules apply. This
proves §1 for the fixed Ward operators. It supplies no license to discard
numerical equations of other operators after the change.

## Checks and scope

From this directory run

~~~sh
python3 -I -B check_signed_stress_pair.py
python3 -I -B check_stress_affine.py
~~~

The first enumerates signed orbits and computes exact rational ranks,
including a cubic outside the isotropic ansatz and a failed compatibility
test. The second checks the transverse perturbation, its rotation,
the zero after projection on the 12 rotation subgroup for that generator,
the spin cancellation and the relative degree-two identity.
It also tests the obstruction space directly. Symmetric products of the
six $v_{ab}$ span $L_2$ by the double contraction formula, with rank
20 on 21 columns. The unrestricted two-slot rank drops from 400 to
364 on $q=-p$, giving $\dim W_4=36$. Add a skew pair for the final tag,
symmetrize the first two slots and project the spanning columns by the
proper signed axes. The rank is **8 before and 8 after** the restriction.
Thus none of the 36 kernel dimensions supplies an invariant
exchange-symmetric obstruction with that tag. This check uses rational
elimination independently of the exchange argument in §6. Neither
program estimates a continuum correlator. The argument above uses the
actual pre-gap Ward and low-field inputs, not the assumption that a
solution exists at the next arity. No change of score.
