# Poincaré covariance of the charges and the large-distance projection of completed products

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D06.2, D08, D12, F05, F06, F07 and F10.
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

* [Lorentz §§1–4](overlap_full_action_lorentz_dec26.md)
  **3e5bd0792d09db3db8eb099817aa2d5e602147a3**.
* [Covariance (1)–(5)](overlap_full_action_covariance_dec26.md)
  **1557853631869268666bd7bf68d3ff42cfce6106**.
* [Positive energy (1)–(6)](overlap_full_action_cone_dec26.md)
  **bcb145815c642316efb7af87b585df84a3adaf51**.
* [Outer (1)–(4) and §4](overlap_full_action_outer_dec26.md)
  **f6e016a76ac6be44a09e20404bb25294e8abe6dc**.
* [Ward (1)–(5)](overlap_full_action_ward_dec26.md)
  **607f2d52319db1f4cb2e03dc23d88e2f89852852**.
* [Symmetry (1)–(7), §§7 and 9](overlap_schedule_symmetry_dec26.md)
  **3d37f7dc1b91786a7556e9a66f32785911267f97**.
* [Algebra (5), (15)–(18), (39)](overlap_supercharge_algebra_dec25.md)
  **5d6e73239bb2937d3225e85794f27910c7446791**.
* [Charges §§1–2, (5)–(8)](overlap_physical_charges_dec25.md)
  **3748d6370edb846beba2f360eb611057151418b2**.
* [Rotations §§1 and 6, (26)–(28)](overlap_rotations_dec26.md)
  **85f13a2f3805d247d5966581607b14f31523f1a6**.
* [Projection to the current multiplet, Lemma 1, Proposition 2, (7), (8), (11)](overlap_higher_projection_dec26.md)
  **b10f9f6848ef295404d57761261cc4d8e24e401d**.
* [Translations §§1–4, (1), (5), (9)–(10)](overlap_schedule_translations_dec26.md)
  **5f988c639db34254db83b538ce41e709b3d2a66e**.

## 1. Translations and boosts

Keep the compact products, space $\mathcal H$
and hypotheses of Lorentz. The input is the
selected zero-energy four-space functional of
the massless SU(2) adjoint Majorana overlap
with spin antiperiodic on all axes, periodic
gauge links and trivial center background.
Keep the saturated coefficients, vacuum and
order of the cutoff and volume limits. Write
$H,\mathbf P$ for the generators of Positive
energy, $U$ for the unitary Lorentz action and
$\Omega$ for the vacuum. The vector $[v]$ uses
$T^\circ$ of Covariance with compact joint tests.

For a fixed spatial unit vector $\mathbf n$
let $P_\parallel=\mathbf n\cdot\mathbf P$ and
$\mathbf P_\perp$ denote the orthogonal part.
Use the analogous decomposition $y_\parallel,
\mathbf y_\perp$ for a spatial translation
$\mathbf y$. Put
$$
      S(s,\mathbf y)=
            \exp(-sH-\mathrm i\mathbf y\cdot\mathbf P),
             \qquad s>0 .
$$
For real $t$ sufficiently small, the time-space
rotation $R_t$ of Lorentz §2 and its self-adjoint
boost generator $K_{\mathbf n}$ give
$$
 e^{-t K_{\mathbf n}} S(s,\mathbf y)[v]
      = S(s\cos t+y_\parallel\sin t,\,
            \mathbf y_\perp+\mathbf n(y_\parallel\cos t-s\sin t))
                                      e^{-t K_{\mathbf n}}[v].       \tag{1}
$$
Indeed both the original and translated
representatives are in some common positive
cone of Lorentz §1. Use Lorentz (5) on each,
the translation rule for the corrected products,
and reduce the interval so the rotated shift
still has positive time.

Both sides continue to a strip
$|\operatorname{Re}t|<\delta$ for some
$\delta>0$ depending on $s,\mathbf y,v$.
For the translation operator on the right
write $t=u+\mathrm i b$ and
$p=s\cos u+y_\parallel\sin u>0$ in this
strip. The real part of its time argument
is $p\cosh b$ and the absolute imaginary
part of the longitudinal argument is
$p|\sinh b|$. By $H\ge|\mathbf P|$ the
spectral multiplier has modulus bounded
by $e^{-p e^{-|b|}H}$ in spectral calculus.
This also gives local derivative bounds.
Thus (1) holds at $t=-\mathrm i\beta$ for
arbitrary real $\beta$. In particular, putting
$U_\beta=e^{\mathrm i\beta K_{\mathbf n}}$,
$C=\cosh\beta$ and $S_\beta=\sinh\beta$,
we get an equality of bounded operators by
density,
$$
    U_\beta S(s,\mathbf y)U_\beta^{-1}
      =\exp\big(-s(CH-S_\beta P_\parallel)
         -\mathrm i y_\parallel(CP_\parallel-S_\beta H)
         -\mathrm i\mathbf y_\perp\cdot\mathbf P_\perp\big).         \tag{2}
$$
Both heat generators are nonnegative.
Taking $\mathbf y=0$ identifies the generators
and taking $s\downarrow0$ gives the spatial
unitaries. Spectral calculus then gives the
real-time relation. Together with ordinary
spatial rotations, this proves the semidirect
product law for the continuous unitary action
of the universal cover of the proper
orthochronous Poincaré group, with translations
$e^{\mathrm i(tH-\mathbf x\cdot\mathbf P)}$
and invariant vacuum. In particular
$$
       e^{-|\beta|}H\le U_\beta H U_\beta^{-1}\le e^{|\beta|}H .
$$
The two operators being compared are
functions of the joint translation spectrum.
Thus every domain $D(H^s)$, $s\ge0$, is
preserved by the group.

## 2. The spin of the closed charges

The two complex rows $Q_\alpha$,
$\alpha=1,2$, and their Hilbert adjoints
are those of Positive energy §§1–3.
With the Weyl representation $d$ of Rotations
(27) in the current chirality, on $D(H^{1/2})$,
$$
    \boxed{\displaystyle
       U(g)Q_\alpha U(g)^{-1}
          =\sum_{\substack{\gamma=1,2\\\mathrm{Weyl\ components}}}
                   d(g^{-1})_{\alpha\gamma}\,Q_\gamma .}            \tag{3}
$$
The adjoint rows have the complex conjugate
matrices. The constant $a>0$ in Positive energy
(2) is unchanged.

Take first the Euclidean spin action on
a compact list and a disjoint enclosing
current representative. In the corrected
coordinates of Covariance §4 this is the
same enclosing operation. Rotating its
profile and applying Algebra (38) to the
single current, the two vector actions
cancel in the Euclidean metric contraction
with the profile gradient. Only the spin
action on its free index remains. The original
single current and any chosen lift in $U$ of
Angular §1 differ by a single null label
on this shell. Thus the following identity
of Rotations (28) holds also for these
products, with $[v],[w]\in\mathcal D_0$
and real $t$ sufficiently small:
$$
 \langle Q_\alpha^*[w],e^{-tK_{\mathbf n}}[v]\rangle
      =\sum_{\substack{\gamma=1,2\\\mathrm{Weyl\ components}}}
         d(t)_{\alpha\gamma}
              \langle[w],e^{-tK_{\mathbf n}}Q_\gamma[v]\rangle .
$$
Here $d(t)$ is the spin matrix for moving
the rotation to the left of the flux,
as in that formula, with the rotation sign
of Lorentz §2. Explicitly the transformed
current on an initial component $\alpha$
has output coefficients $d(t)^{-1}_{\alpha\gamma}$
after the vector contraction, so the flux on
a transformed input has the displayed $d(t)$.
It is the exponential of the single-current
spin matrix with the corresponding inverse
sign. Its continuation is the same Weyl matrix
$d(g)$ for the boost $g=R_{-\mathrm i\beta}$.

Both $[v]$ and $Q_\gamma[v]$ have compact
positive representatives, choosing a common
cone also containing the shell. The two
sides are therefore analytic on a vertical
strip by Lorentz (5). At $t=-\mathrm i\beta$
the equality holds for every $[w]$ of the
adjoint core by Positive energy §3. It gives
the operator identity on $[v]$ by closedness
and adjoint duality. Use the core for $H^{1/2}$,
the bound of Positive energy (5) and §1 to
extend it to that domain. This proves (3)
for boosts, with spatial rotations given
by the same real transformation and translations
by Positive energy §3. Taking matrix elements
against $D(H^{1/2})$ gives the adjoint statement
on that same domain.

## 3. Direction-independent projection at large distance

In expectation notation in this section a list
means its corrected product. Let $W,A$ be fixed
compact lists and $T_x$ the simultaneous
translation by $x$. Write $\mathsf E_0$ for
the projection onto the translation-invariant
vectors in the indicated direction of reflection.
This is $\mathbf 1_{\{0\}}(H)$ in the time frame
by Positive energy (4). There is a bilinear
form $L$ such that for $r=|x|$ sufficiently
large,
$$
 \begin{aligned}
      |\omega(W\,T_x A)-L(W,A)|&\le
             \begin{cases}
              C_{W,A}r^{-2} & (W,A\ \mathrm{even}),\\
              C_{W,A}r^{-3}\log r & (W,A\ \mathrm{odd}),
             \end{cases}\\
     L(\Theta W,A)&=\langle[W],\mathsf E_0[A]\rangle
                       \quad(W,A\text{ in }x_4>0).
 \end{aligned}                                                       \tag{4}
$$
Both values for different parities are zero.
The form is unchanged by independent
translations of the lists. For odd $A$ it
vanishes.

Here are the details. In every oriented
coordinate direction the full space has the
spectral cone by Positive energy §2. Thus the
proof of Outer (3) now applies with the
projection to the old subspace replaced by
the **identity** and $\mathsf E_0$ taken on
the full space. Indeed the directional
pairings (2) of Outer then coincide on
overlaps simply because both are the same
expectation. The analytic tubes, sign laws
and bounds of Proposition 2 of Projection
to the current multiplet hold with this
replacement. Alternatively use the same
argument on the original completed lists
before the isometry of Covariance §4.

For a coordinate direction $a$ with
$s=x\cdot a\ge r/2$, take the plane at
$s/2$. The two vectors, in the frame
of this plane, come from $\Theta_a W$
and $A$ translated by $(s/2)a$ and a
tangential shift on the second. For odd
vectors the two bounds of order
$s^{-3/2}\sqrt{\log s}$ multiply. For
even vectors insert $\mathsf E_0$ and
its complement. The complementary bounds
multiply to give $C_{W,A}s^{-2}$ and the
invariant part is independent of $s$ and
the tangential shift by spectral calculus.
These invariant parts agree for distinct
perpendicular directions by taking $x$
large along the sum of their unit vectors.
For opposite directions use a third axis.
This gives (4), including the second line
by taking $x$ along positive time. Shifting
either list changes only the displacement
and proves independent translation invariance.

## 4. The Lorentz action on zero energy

One cannot infer trivial action of the
Lorentz group on $\ker H$ just by transforming
the translation spectrum. Here we have
$$
     \boxed{\quad L(W,u A)=L(W,A)
                       \quad(u\in\operatorname{Spin}(4)),\qquad
             U(g)\mathsf E_0=\mathsf E_0\quad
                       (g\in SL(2,\mathbb C)).\quad}                \tag{5}
$$

In the corrected presentation define the
reflection $\Theta_a$ for any real unit normal
$a$ by carrying the time reflection through
a rotation. This is independent of the choice
by the intertwining with spatial rotations.
Its positive form and translations are the
transport of the time form and translations
by Covariance (1). Since (4) holds for every
displacement, the invariant pairing in the
direction $a$ again gives $L$. In particular
for any compact list $B$,
$$
                L(\Theta_a B,B)\ge0 .
$$
One can first translate $B$ into its positive
half. If this expression is zero, pairing
its projected vector with the reflected vector
of any translated $W$ gives $L(W,B)=0$.

For even $A$ and perpendicular normals $a,b$
put $B=A-\Theta_a\Theta_b A$. These reflections
commute on even lists and square to one.
This follows for coordinate normals from Outer
§1 and for the given pair by simultaneous
rotation. Thus $\Theta_a B=-\Theta_b B$.
The two nonnegative expressions above have
opposite signs, so both vanish. Consequently
$L(W,\Theta_a\Theta_b A)=L(W,A)$.
Such double reflections act as plane rotations
by $\pi$ on even lists. Their products give
every rotation. Indeed take one axis perpendicular
to a desired two-plane, and in that plane
two lines making half the desired angle.
Compose the two half turns in the planes of
that perpendicular axis with each line in
the appropriate order. The common axis is
reversed twice and the action on the desired
plane is the product of the two line
reflections. The lifts differ at most by the
central sign, trivial in even parity. For odd
$A$ the assertion already follows from (4).
This proves the first part of (5).

For positive supports (4) now gives
$\mathsf E_0[uv]=\mathsf E_0[v]$ whenever
the transformed supports stay positive.
This proves the spatial statement first.
For each sufficiently small real angle apply
Lorentz (5), then continue inside its strip to
imaginary angles. This proves
$\mathsf E_0U(g)=\mathsf E_0$ on the dense
domain and hence everywhere. Use inverses and
adjoints for the order in (5). In addition
$\mathsf E_0 Q_\alpha[v]=\mathsf E_0 Q_\alpha^*[v]=0$
by the invariant kernel statement of Positive
energy §3. In expectation notation the same
gives
$$
          L(W,\mathsf q_\alpha A)=
          L(W,\bar{\mathsf q}_{\dot\alpha}A)=0                      \tag{6}
$$
after a common translation of the inner list
and its enclosing profile into the open
positive half.

All results concern the common four-space
polynomial products. The decay in (4) is
towards an invariant projection, which can
have rank greater than one. It gives no lower
bound on the strictly positive energies.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
