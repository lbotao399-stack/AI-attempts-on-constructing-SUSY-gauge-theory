# A single action of either supercharge and of angular momentum in every dimension

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D06.2, D08, D09, E12.2, E14.2, F05 and F06.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **8fe34ccf818e7750409273e3bd343a27caa83c1f**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use Proposition 118.6 and Lemma 118.7 on pp. 954–955
through the separated estimates for ordered insertions.
The conclusions are conditional on the adjoint inputs
below, with the same hypotheses and choice of limits.

* [Selection (1)–(3)](overlap_full_action_selection_dec26.md)
  **c47c278f5e4a4b6394f08b686e5bd419a4420732**.
* [Flux (1)–(6)](overlap_full_action_flux_dec26.md)
  **9316e4b64ba9e0dbcae94c8efed73b8657c4bad3**.
* [Pair (1)–(7)](overlap_full_action_pair_dec26.md)
  **e4f397474e36df99d9ca7162955a1160ef5e2816**.
* [Return (1)–(5)](overlap_full_action_return_dec26.md)
  **b6feb990635d49475411435d7399f062e56ea721**.
* [Short §§1–2](overlap_schedule_short_distance_dec26.md)
  **405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2**.
* [Generation §§2–6](overlap_schedule_generation_dec26.md)
  **702d2bc52d65bc6a58f90f4540b00a5fa5a1c3b1**.
* [Columns (4)–(8)](overlap_schedule_columns_dec26.md)
  **0af3494e8e99bbc22130965f8848da43fbe0af50**.
* [Limits §§1, 4 and (8)](overlap_schedule_limits_dec26.md)
  **6cb1cb6755310124994ad9b99596bf95b2c66336**.
* [Translations (1)](overlap_schedule_translations_dec26.md)
  **5f988c639db34254db83b538ce41e709b3d2a66e**.
* [Older (10), (14) and Corollary 3](overlap_schedule_older_fields_dec26.md)
  **9619a59c52f07cfea9d24405b46bfa1a675e0575**.
* [Angular action (2)–(5)](overlap_cubic_rotations_dec26.md)
  **761076e776bd379ccd248d98130a9c9072e2fe91**.
* [Higher action (1), (15)](overlap_higher_action_dec26.md)
  **291da9587c301e16e86a6a5c23bbd411f8a86413**.

## 1. The result

Use Selection and the centered fields of Flux (1).
Keep the massless adjoint Majorana overlap, the
four-axis antiperiodic spin, periodic SU(2) links,
trivial center background and all saturated
components with the same vacuum. Write
$A(g)=\overline O(V;g)$ for a single field
of top $w$ including one-position derivative
coordinates, on a compact smooth test $g$.
The equalities below are in all pairings with
separated exterior words $W$ of the same
arbitrary-dimensional local polynomial list.
Use the original units of Flux (2)–(3).

**Theorem.** For every $w$ there are unique linear
maps $\mathsf Q_\alpha,\overline{\mathsf Q}_{\dot\alpha}$
from the quotient of top $w$ in Flux (1) to that of
top $w+1/2$, and $\Sigma_{\rho\sigma}$ from the
first quotient to itself, with
$$
 \boxed{\begin{aligned}
    \mathsf q_\alpha A(g)&=\overline O(\mathsf Q_\alpha V;g),\\
    \bar{\mathsf q}_{\dot\alpha} A(g)
             &=\overline O(\overline{\mathsf Q}_{\dot\alpha}V;g),\\
    \mathsf M_{\rho\sigma}A(g)
             &=-A\big((y_\rho\partial_\sigma-y_\sigma\partial_\rho)g\big)
                         +\overline O(\Sigma_{\rho\sigma}V;g).
 \end{aligned}}                                                     \tag{1}
$$
Here $y$ is the field position. The spinor components
$\alpha,\dot\alpha$ and different coordinate axes
$\rho,\sigma$ are fixed. Each operation is compatible
with the inclusions from the lower tops. The maps are
independent of the exterior word and of all choices
of the shell and the inner averaging tests in the
proof. No enlargement of the dimension bounds with
the number of exterior labels is needed.

By Flux §2 the first two identities hold for
$w\le4$ and the third for $w\le9/2$. We proceed
by induction, for each operation using every
smaller top in the same input parity. We will
prove the statement simultaneously for all
coordinates of a top, including differentiated
profiles.

## 2. A radial inner test

Let $q$ be an interior level of Short with
spacing $a_q$ and $M=M_{0,q}$. Choose a smooth
radial $\chi$ supported in a ball about zero,
of integral one. Choose $\phi$ smooth compact,
one on a strictly larger ball. In the intervening
open annulus choose a smooth radial test $\psi_2$
of integral one. Keep an interior test $\psi_{12}$
of integral one as in Pair. For a shape $\varphi$
use $\varphi_z(y)=\varphi((y-z)/a_q)$ and put
$$
               g_q(y)=a_q^{-4}\int g(z)\chi_z(y)\,d^4 z .          \tag{2}
$$
For every fixed number of derivatives,
$g_q-g$ is bounded in that seminorm by $C_g a_q$
by Return (5). For large $q$ all supports in (2)
are in a fixed neighborhood disjoint from $W$.
An outer choice of $f$ in Flux can be kept one
there throughout.

Write $\mathsf M_{\rho\sigma,z}$ for (3) of
Flux with $x_\rho-z_\rho$ and $x_\sigma-z_\sigma$
as coordinate multipliers. Then
$$
        \mathsf M_{\rho\sigma,z}
          =\mathsf M_{\rho\sigma}-z_\rho\mathsf p_\sigma
                                     +z_\sigma\mathsf p_\rho .
$$
For the odd operations use their ordinary
expressions with no coordinate change.
Flux §§2–3 gives the following local formulas.
$$
 \begin{aligned}
 \mathsf q_\alpha A(g_q)
   &=a_q^{-4}\int g(z)\mathsf q_\alpha A(\chi_z)\,d^4z,\\
 \mathsf M_{\rho\sigma} A(g_q)
       +A((y_\rho\partial_\sigma-y_\sigma\partial_\rho)g_q)
   &=a_q^{-4}\int g(z)
                     \mathsf M_{\rho\sigma,z} A(\chi_z)\,d^4z .
 \end{aligned}                                                       \tag{3}
$$
The barred current uses the first formula with
its own component. Indeed for the second formula
the translation terms give
$A((z_\rho\partial_\sigma-z_\sigma\partial_\rho)\chi_z)$
under the integral. They equal the same expression
with $y$ in place of $z$ by radiality of $\chi$.
The equality is between the whole test functions
before any of the profile derivatives in $A$
are applied. In both formulas we can put $f=\phi_z$
in each integrand by independence of the enclosing
surface. This replacement is justified pointwise
before integration, and all the new test families
have positive separations at each fixed $q$.

Write $S_z$ for the resulting shell on the left
of $A(\chi_z)$ in each integral. Its first fields
are $J$ or $\bar J$ on $a_q^{-1}(\partial_\mu\phi)_z$,
or $\Theta$ on the scaled fixed shapes
$(y_\rho\partial_\mu\phi)_z$ with the indicated
axis exchange. Here the coordinate and derivative
inside the parentheses act on the unscaled shape.
Thus for the two rows of Pair (1) the first
coefficient costs, respectively,
$$
      C M^{1/2+\epsilon},\qquad C M^\epsilon,\qquad
                                  \epsilon=1/100                     \tag{4}
$$
in front of unit-size $O^{[q]}$ directions. This
uses Short (4) and Return (1), since the original
tops are $7/2$ and $4$, with the factor
$a_q^{-1}=M/a_0$ only for the currents.
The second field costs $C M^{w-4+\epsilon}$.
All these statements apply also to fixed linear
combinations with lower parts and derivative
coordinates. They use the full matrix bound
at the top of each input.

## 3. The lower direction inside the shell

Use $\sigma=1/2$ for the first two actions,
$\sigma=0$ for the angular coefficient, and
$\varpi=w+\sigma$. Pair (1) applies at every
new step of the induction. Normalize the second
input at $q$ using the same bound
$c_q=C M^{w-4+\epsilon}$ in all summands of
the shell. Denote the resulting unit-size
second field by $A_{2,z}$. Apply Pair (2) to
each normalized first field of (4) with this
second input, choosing the same subtraction
$D_{2,z}$ of Pair (7). In particular it is
independent of $\mu$ and of the two coordinate
multipliers in the angular shell.

Keep the exterior word fixed. The mean of
$S_z A(\chi_z)$ is zero by Flux §2, since
$S_z$ encloses the entire insertion in this
expectation. The same holds for $S_zD_{2,z}$
since $D_{2,z}$ is strictly inside. These
statements use the **sum** over the shell
components. After summation the connected
pairings on the left of Pair (2) can therefore
be replaced by ordinary pairings. The fields
$B_z$ on its right are centered. We obtain
$$
 \begin{aligned}
 \omega(S_z A(\chi_z) W)
   &= c_q\,\omega(S_z D_{2,z}W)
        +\sum_{\substack{i\\\mathrm{shell\ terms}}}
                 c_{q,i}\,\omega(B_{i,z}W)
        +\mathcal E_q(z),\\
     |c_{q,i}|&\le C M^{\varpi-4+2\epsilon},\\
     |\mathcal E_q(z)|&\le C_W P_q^C
                       M^{\varpi-4+2\epsilon-\varpi-1+7\epsilon/2}
                    = C_W P_q^C M^{-5+11\epsilon/2}
                       \qquad\text{as an upper bound}.
 \end{aligned}                                                       \tag{5}
$$
Here $B_{i,z}$ includes the two mean terms
of Pair (7) with their signs, and $c_{q,i}$
includes both normalizations and the shell signs.
$P_q$ is the scale factor of Short (1). The
estimates are uniform over the centers in (2).
The integral in (3) thus has error at most
$C_{g,W}P_q^C M^{-1+11\epsilon/2}$ from (5).

For each $B_{i,z}$ apply Return (3) with input
top $\varpi$ and the identity operation. It
gives a single physical direction of top
$\varpi$ on $g$, up to the stated error there.
For the first term on the right of (5) the
field $D_{2,z}$ has top at most $w-1$ on
$\psi_{2,z}$. Return it by Short (4), with
all derivative slots retained. Its physical
direction still has top at most $w-1$. For the
odd shell apply (1) at this lower top directly.
For the angular shell the inductive result
combined with Flux (4) gives, for a lower
direction $U$,
$$
 \begin{aligned}
  \mathsf M_{\rho\sigma,z}\overline O(U;\psi_{2,z})
    &=-\overline O\big(U;((y_\rho-z_\rho)\partial_\sigma
                      -(y_\sigma-z_\sigma)\partial_\rho)\psi_{2,z}\big)
            +\overline O(\Sigma_{\rho\sigma}U;\psi_{2,z})\\
    &=\overline O(\Sigma_{\rho\sigma}U;\psi_{2,z}) .
 \end{aligned}                                                       \tag{6}
$$
This uses the radial shape also when $U$
has a nonzero derivative coordinate. The
coefficient action on such a coordinate
already includes rotation of its derivatives.
The first term in (6) applies the coordinate
to a zero function.

Thus for the whole first term of (5) we may
use Return (3) with $w$ as the ambient input
top, actual input at most $w-1$, and the
physical operation through that lower top.
It is fixed by induction, with precisely
the shift $\sigma$ in every smaller space.
In particular Return (4) uses the larger
normalization $c_q$, including for the
last Taylor order in that proof. Its output
also has top at most $\varpi$. There is
no independent estimate here for a single
summand of the shell acting on $D_{2,z}$.

## 4. Identification of the direction

Let $B(g)$ denote any left side of (3) with
$g$ in place of $g_q$, including its orbital
term for the angular case. For fixed exterior
tests, replacement of $g_q$ by $g$ in those
left sides costs $C_{g,W}a_q$ by (2) and
Limits §§1, 4, (8) applied on the fixed shell,
with the enlargement in Short §1. Combining
(3)–(6) and Return (3), there is a direction
$v_q$ at top $\varpi$ independent of $g,W$,
with
$$
  \left|\omega(B(g)W)-
                \omega(\overline O(v_q;g) W)\right|
      \le C_{g,W}P_q^C M^{-1+11\epsilon/2}
      \le C'_{g,W}M^{-9/10} .                                      \tag{7}
$$
Indeed $1-11\epsilon/2=189/200>9/10$
and $P_q^C\le C_\delta M^\delta$ for
every $\delta>0$. The directions use one
family of coefficients at the origin in Pair,
then its centered translations and the finite
Taylor sums in Return. No coefficient depends
on which center contributes to the test in (2).

In the output quotient choose a basis of the
dual from the functionals of Flux (1), possible
by separation. Every coordinate of the class
of $v_q$ converges on this basis by (7).
The inverse of the resulting fixed matrix
therefore gives convergence in the quotient
with error at most $C M^{-9/10}$ in any fixed
norm. In dimension zero use the zero direction.
Apply (7) again to any other exterior test to
obtain (1) with the same limit. The construction
gives exact matrix entries by the values on
that finite basis. It does not supply closed
numerical values for those interacting pairings.

If the input direction vanishes in Flux (1),
include the disjoint shell in the spectators,
with the graded permutation sign when necessary.
The orbital term also vanishes on every test,
so the output direction is zero. This proves
descent. Linearity and compatibility on lower
spaces follow by uniqueness, including the
values already fixed on low fields. Applying
the induction in both parities proves (1) at
every finite dimension. Only the number of
basis tests at the particular top enters this
argument.

The conclusion concerns a single transformed
field tested away from all other positions.
There is no assertion here of a complete
coincidence prescription or of convergence
of real-time charge approximants.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
