# Vanishing of the outer surfaces with every internal polynomial coincidence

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

* [Selection §§1–2](overlap_full_action_selection_dec26.md)
  **c47c278f5e4a4b6394f08b686e5bd419a4420732**.
* [Flux (1)–(6)](overlap_full_action_flux_dec26.md)
  **9316e4b64ba9e0dbcae94c8efed73b8657c4bad3**.
* [Contacts §§1–4](overlap_full_action_contacts_dec26.md)
  **8bfeb1bac0f827d795692e19a75b7237e6197959**.
* [Symmetry §§1–2, Theorems 1–4](overlap_schedule_symmetry_dec26.md)
  **3d37f7dc1b91786a7556e9a66f32785911267f97**.
* [Equations §§1–4, (1)–(18a)](overlap_schedule_field_equations_dec26.md)
  **674823e519b703f01a1f50f78ac91f3258a65b38**.
* [Translations §§1–4, (1), (5), (9)–(10)](overlap_schedule_translations_dec26.md)
  **5f988c639db34254db83b538ce41e709b3d2a66e**.
* [Limits §§4–5, (8)–(11)](overlap_schedule_limits_dec26.md)
  **6cb1cb6755310124994ad9b99596bf95b2c66336**.
* [Reflection §5](overlap_schedule_reflection_dec26.md)
  **beb174559c379ad9e4ffc9b8e89671e49aeee1ba**.
* [Generation §1 and Corollary 2](overlap_schedule_generation_dec26.md)
  **702d2bc52d65bc6a58f90f4540b00a5fa5a1c3b1**.
* [Projection to the current multiplet, Lemma 1, Proposition 2, (7), (8), (11)](overlap_higher_projection_dec26.md)
  **b10f9f6848ef295404d57761261cc4d8e24e401d**.
* [Cone (5)–(6), Proposition 1 and Theorem 3](overlap_forward_cone_dec26.md)
  **d62c681a43badce702f3eccd0bf1cf00f0b3b70a**.
* [Rotations §§1–3, Lemma 3, (22)–(26)](overlap_rotations_dec26.md)
  **85f13a2f3805d247d5966581607b14f31523f1a6**.
* [Current limits Lemma 2](overlap_charge_limits_dec26.md)
  **1674ccac109997ba31e4f3eac881633488875086**.

## 1. Enlarging the positive form

Keep Selection (1)–(3), in particular the same
massless SU(2) adjoint Majorana overlap with four
antiperiodic spin axes, periodic gauge links, trivial
center background, all saturated terms and one vacuum
denominator. Use its four-space expectation $\omega$,
after the microscopic limit at fixed period and the
selected period limit. The vacuum energy density
$e$ of the old functional is zero. Here a product
means $T$ of Contacts §1 on compact smooth joint
tests. All positions within a product may coincide.
We take finite linear combinations of such products
including the empty product $1$. This note uses local
polynomial fields throughout.

For an oriented unit coordinate vector $a$ use
$\Theta_a$ for the antilinear reversal at the
plane $x\cdot a=0$. Let $\mathcal H^a$ be the
completion of the product classes $[W]_a$ on its
open positive side in the seminorm from
$$
      \langle[E]_a,[F]_a\rangle=\omega((\Theta_a E)F).              \tag{1}
$$
The two supports are separated. This is positive
by Translations (9)–(10), using a proper signed
permutation for the reversed orientation. Contact
corrections across this plane vanish. The adjoint,
multiplication in disjoint regions, graded signs,
and transport under proper signed permutations
are those of Translations and Reflection. In
particular, the transformations on a joint test
are pullbacks of its positions and the transformations
on its ordered labels. They obey
$\Theta_{-a}\Theta_a W=(-1)^{|W|}W$ on a homogeneous
product of parity $|W|$. Indeed the sign from
opposite normals on a spinor is minus one, reversal
occurs twice, and vector and derivative directions
return unchanged. For even products the double
reflections in distinct coordinate planes used
in Rotations §3 commute and square to one. Their
spin lifts commute up to the central sign, which
is one in this parity. These statements concern
actions on words, without any need for the
reflections to preserve a given half.

Write $T_v$ for translation of the supports by $v$.
All translates of each fixed reflected pair in
(1) are bounded with the same compact test
seminorms by Translations §3 and Limits §5.
For $t\ge0$ put $b(t)=\|[T_{ta}W]_a\|$ before
requiring that translation descend to the quotient.
Then
$$
    b(t)^2=\langle[W]_a,[T_{2ta}W]_a\rangle
           \le b(0)b(2t),\qquad
    b(t)\le b(0)^{1-2^{-j}} b(2^jt)^{2^{-j}}
                 \quad(j\ge1).
$$
The first inequality handles a null input. For
$b(0)>0$ the uniform upper bound gives $b(t)\le b(0)$.
The descended contractions are symmetric by the
same translation identity and positive by halving
$t$. They are strongly continuous since translation
of compact joint tests is continuous on bounded
sets of translates and the contractions extend
by density. Tangential translations give strongly
continuous unitaries with both signs. Thus we have
commuting translation operators
$e^{-tH_a}$ and $e^{-\mathrm i v\cdot\mathbf P_a}$
for $t\ge0$ and $v\cdot a=0$, with $H_a\ge0$
and joint spectral calculus. Differences of test
translates converge after division by their step
to the corresponding test derivatives with minus
sign, also in (1). This applies iteratively and
puts the classes in the domains of all finite
products of these generators.

## 2. Projection and the two reflection directions

Let $P_a$ be the projection onto the closed subspace
generated by **separated** words of the old current
multiplet in the common coordinates. This is an
isometric copy of the old space by Selection §2,
Generation Corollary 2 and the signed-axis action.
The scalar product of such words uses only separated
positions, including after reflection, with the
same old one-position means. Point words used on
the old space are limits of their mollifications
there. The subspace reduces translations since it
is preserved by the self-adjoint heat operators
and by both tangential shifts. The old bound
$H_a\ge|\mathbf P_a|$ and rotation and boost
identities hold on this subspace. We make no
density assumption on it in (1).

For $X,Y$ on opposite sides in that order,
consider
$$
            \langle P_a[\Theta_a X]_a,P_a[Y]_a\rangle .              \tag{2}
$$
The plane can be moved in the gap by commuting
the heat operator with the projection. We verify
that Lemma 1 of Projection to the current multiplet
applies with these spaces. If $a,b$ are distinct
separating directions for nonempty supports, after
translation $X$ is in the strictly negative quadrant
and $Y$ in the strictly positive quadrant of these
two perpendicular coordinates. Let $V$ be the
unitary quarter-turn from the old $b$ space to
the old $a$ space and $B=e^{-\pi K/2}$ the old
positive self-adjoint boost operator there, with
the orientation of that lemma. Old quadrant words
$Y$ give a core for $B$ on which $B[Y]_a=V[Y]_b$.
Both the strip-density proof and the graph-core
proof in that lemma use only old words. Put
$$
  x_a=P_a[\Theta_aX]_a,\quad x_b=VP_b[\Theta_bX]_b,\qquad
  y_a=P_a[Y]_a,\quad y_b=VP_b[Y]_b .
$$
With $Y$ old, $\langle x_b,By_a\rangle
=\omega(XY)=\langle x_a,y_a\rangle$ for every $X$.
With $X$ old the $x_b$ run through the same core
and $\langle Bx_b,y_a\rangle=\langle x_b,y_b\rangle$
for every $Y$. Hence $Bx_b=x_a$, $By_a=y_b$
for the general words, proving equality in (2).
For an empty support use the vacuum.

Let $\mathsf E_0$ denote the invariant projection
on the old space for the indicated axis. Proposition 2
of the same reference now gives, at all sufficiently
large $r$,
$$
   \begin{aligned}
      \|P_a[T_{ra}W]_a\|&\le C_W r^{-3/2}\sqrt{\log r}
                                        &&(|W|=1),\\
      \|(1-\mathsf E_0)P_a[T_{ra}W]_a\|&\le C_W r^{-1}
                                        &&(|W|=0).
   \end{aligned}                                                     \tag{3}
$$
Indeed the complex translations in (4) of that
reference occur between projected vectors and
the continuations glue by (2). The circle estimates
use the radius of one ball containing the original
supports, the two reflected norms at fixed shifts,
the sign and character laws in §1 and the spectral
inequality on the old space only. They never
differentiate an individual point of $W$.

## 3. The exterior flux

Use the currents $J,\bar J$, symmetric stress
$\Theta_{\mu\nu}$ and operations
$\mathsf q_\alpha,\bar{\mathsf q}_{\dot\alpha},
\mathsf p_\nu,\mathsf M_{\rho\sigma}$ of Flux
(2)–(3). These use the current on the left with
the derivative of an enclosing profile. They
are independent of this profile if it is one
near the enclosed supports and has support
away from every exterior insertion. Indeed each
divergence including its profile derivatives is
a single centered null label by Symmetry Lemma 1.
Equations Theorem 1 kills it on a difference of
profiles away from the whole product even with
internal coincidences. For the angular operation
apply this with the difference multiplied by
$x_\rho$ or $x_\sigma$ and cancel the antisymmetric
part of the stress by the same theorem. We can
equivalently take the symmetric average in the
enclosing shell. For disjoint groups the action
is the graded sum on the groups, by adding disjoint
profiles.

**Theorem.** For every product $W$ in §1,
$$
   \boxed{\quad
    \omega(\mathsf q_\alpha W)=\omega(\bar{\mathsf q}_{\dot\alpha}W)
      =\omega(\mathsf p_\nu W)=\omega(\mathsf M_{\rho\sigma}W)=0 .
         \quad}                                                      \tag{4}
$$

**Proof.** Use $f_R(x)=\eta(|x|/R)$ where $\eta$
is smooth, one up to one and zero from two on.
Take $R$ large enough to enclose all of $W$.
With $s=x\cdot a>|x|/4$ take the plane at $s/2$.
A one-point current on the vacuum on that side
belongs to the old subspace. This statement at
a point follows by taking its mollifiers in the
old norm with the same positive margin. Their
pairing with the other vector tends to the
point expression and gives the same distribution
by testing on a patch with a fixed plane. Thus
the other vector in (1) may be projected. By
Current limits Lemma 2 and (3), for $W$ odd,
$$
   |\omega(J_{\mu\alpha}(x)W)|
     \le C_W s^{-5/2}s^{-3/2}\sqrt{\log s}.
$$
The opposite chirality has this bound also.
Integrating against a derivative of $f_R$
costs at most $C_W R^{-1}\sqrt{\log R}$.
For even $W$ both terms vanish by parity.

For the stress take $W$ even, the only nonzero
parity. The stress vector is orthogonal to the
old invariant subspace by Rotations Lemma 3.
Its positive-mass part has norm bounded by
$\epsilon(s)s^{-3}$ with $\epsilon(s)\to0$.
The remaining vector is a Hessian of an old
vector orthogonal to the invariants, with
derivatives of order $j$ bounded by $C_j s^{-1-j}$.
Using (3) gives, on each such cone in the shell,
$$
 \omega(\Theta_{\mu\nu}(x)W)
       =F^{>,a}_{\mu\nu}(x)+\partial_\mu\partial_\nu P^a(x),
 \qquad |F^{>,a}|\le\epsilon_W(R)R^{-4},\qquad
 |\partial^jP^a|\le C_{W,j}R^{-2-j},
$$
with $\epsilon_W(R)\to0$. For differentiation
hold the plane fixed locally and use the heat
law of the potential, as in Rotations (22).
For translations the bound after integration
is $C_W/R$. For a rotation the first term costs
$C\epsilon_W(R)$. On two cones subtract the
expressions for the **same** expectation, bounding
the difference of the Hessians by
$2\epsilon_W(R)R^{-4}$. Integrate on rays to
infinity twice as in Rotations (23). For
$j=0,1$ the difference of derivatives of the
potentials is bounded by
$C\sup_{r\ge R}\epsilon_W(r)R^{-2-j}$.
For radial $f_R$ the angular integrand from
a Hessian is the divergence of Rotations (24).
Insert a smooth partition of unity of degree
zero on the cones. Integrate by parts and
subtract one common potential wherever the
derivatives of the partition are summed.
The bound is
$$
       C R^4 R^{-1}\sup_{r\ge R}\epsilon_W(r) R^{-3}.
$$
It tends to zero. All the original values are
independent of $R$, proving (4). $\square$

## 4. One active label beside general exterior products

The single-field equations of Symmetry (2) hold
also when all the exterior products have internal
coincidences. For this assertion the exterior may
also include the observations of Contacts with
their stipulated margins from the profile and
the active insertion. No expectation at infinity
with observations is needed.

To see this take the divergence label of §3
on $f$ and one active label on $g$, with $f=1$
near $\operatorname{supp}g$. Their completed
product equals the enclosing insertion, since
in the profile-derivative convention the supports
of the differentiated profiles are disjoint from
$g$. Apply Contacts (1). There is one incident
set. In the angular case use the two divergence
labels on $x_\rho f$ and $x_\sigma f$ with the
relative minus sign of Flux (3). Use an exactly
symmetric representative for the stress, obtained
by the average in §3. The terms with undifferentiated
$f$ then cancel even inside $T$ by linearity.
In all cases the result is a finite sum of
single fields and numbers on derivatives of $g$,
with at most one coordinate multiplier. The
derivatives acting on $f$ in the contact vanish
on the plateau.

For a constant multiplier the difference from
Symmetry (2) is a single label with profile
derivatives and a number times $\int g$.
For the angular difference move each multiplier
into the test using
$x_\rho\partial^\beta g=\partial^\beta(x_\rho g)
-\beta_\rho\partial^{\beta-e_\rho}g$ with the
second term omitted when $\beta_\rho=0$.
Here $\beta$ is a derivative multi-index and
$e_\rho$ its unit increment. Thus the difference
is a sum of such expressions on $g$ and on
$x_\lambda g$, with constant coefficients.
It vanishes against every separated local
exterior by Symmetry (2) and $e=0$. Translate
that test and the entire separated exterior
together by an arbitrary vector $v$. The
constant-coefficient expressions are unchanged
except for replacing $x_\lambda$ by $x_\lambda+
v_\lambda$. The coefficient of each $v_\lambda$
therefore vanishes separately, for every $g$.
Use this also on $x_\lambda g$ to remove those
terms at $v=0$. In each resulting single expression,
take the exterior empty to kill the scalar after
centering, and use Equations Theorem 1 on the
remaining centered null. This proves the assertion.
Any relation between single representatives in
the transformed current, in particular an improvement
identity of Flux §4, passes by the same null theorem.

This gives (4) on the full polynomial list and
the one-position identities beside general exterior
products. It does not split an enclosure into
individual shells through overlapping supports,
or impose the old spectral condition on the
orthogonal complement in (1).

Signed by OpenAI Codex GPT-6 /root under Li Botao.
