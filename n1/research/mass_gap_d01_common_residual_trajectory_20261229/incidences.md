# Rough plaquettes, curvature, local subtractions and the normalized defect

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap D01.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/3440473a3b3fde16615456e17d7ae9a1840252b9).

Keep the notation and hypotheses of [Mixing](mixing.md)
and [Measurements](measured.md). This is a statement about
the **actual** regulated insertion, on either charge and
in the reflected convention. We indicate explicitly which
zero-mass data are used as normalization coefficients.
The individual Ward operation on a nonsmooth coefficient
is the transpose on the whole density as in
[Coefficients (2)–(3)](../overlap_adjoint_20261205/overlap_local_ward_coefficients_dec28.md).
A second breaking inside a product remains a spectator
in that operation. There is no pointwise derivative
of an indicator.

## 1. A failed occurrence

For the complete root test of [Rough §2](../overlap_e08_same_source_coincidences_20261229/rough.md)
use the same event on the whole massive row,
including both one-slot terms and its explicit new
parts. Separate off the latter by Mixing (1).
Their startup costs satisfy Mixing (3), also with
the test. Indeed keep all the negative decisions
and the first failed face and use the weighted
joint first push of
[Startup §§2–4](../overlap_adjoint_20261205/overlap_breaking_multiple_start_dec28.md).
The additional polynomial in $1+b_N$ and the
powers of the last ratio are allowed there.
Through this first push there is no scalar by
parity. Thereafter (4) of Mixing applies to the
whole masked soft row. The same reasoning works
for a specified failed-stencil split with the
placement of [Support §2](../overlap_adjoint_20261205/overlap_regulator_support_dec27.md).

For the old masked stencil use the exact basis
change (3) of Rough with its **reference**
coefficients, now as a polynomial on the new
ket. The restored $Z_N\mathcal E_2$ is the
whole old stencil, with the prescription of
Mixing §3. The current term is on its profile
difference. The remaining bracket obeys
Mixing (6) on the unperturbed propagation.
To check this last precision, for the unread
negative part use the downward product from
$N-1$ after paying the missed ratio and first
projection by the initial bound in Rough §2.
For the positive part use item 3 of that section
before estimating the multiplier $Z_N$. Its
relevant coefficient on the **reference** law
is at most $C M^{-2+2\eta+2\epsilon_1}$.
The calculation after Mixing (6) is unchanged,
including the subtraction of the unmasked
equation. This is where it matters that the
charge argument was on the reference integration.
No vanishing by charge is asserted on the
perturbed links with the hard test. Now apply
Mixing (7) and §5, including the mixed contact
with the mass. This keeps the actual failed
singleton.

Each resulting completed product differs from
its reference limit calculation at a fixed stop
by at most $E_N\rho$. For an unmeasured product
with a failed entry use [Rough (4)](../overlap_e08_same_source_coincidences_20261229/rough.md)
at zero and this bound. Since for
$S_N=\exp((\log\log y)^2)$ one has
$S_N^{7/4}=o(N^{\theta/2})$ on a plateau, the
right side is $O(\exp(-c S_N^{7/4}))$.
The proof of Measurements (1) now applies,
including all the extra startup tests. Its
leading factor even with the polynomial
absolute envelope gives
$$
               \sum_\lambda\|U_{\lambda,m}(L)\|_{\rm TV}
                            \le C e^{-c S_N^{3/2}} .               \tag{1}
$$
Here $L$ contains at least one such occurrence.
This includes repeated rows sharing faces. No
separate event gain per occurrence at one face
was used. The complementary successful expression
is defined by subtraction on all sublists. The
difference made by keeping only those expressions
has the same bound by finite telescoping.

## 2. The force can still be tested by either clover

Use [Force (1)–(5)](../overlap_e08_same_source_coincidences_20261229/force.md). In the first line
of (1) there the new $cm(2-m)K$ and $cm R$ of
$b_6(m)$ cancel **exactly** with the changes in
$\mathcal E_2(m)$ relative to $c\mathcal E_2$.
The next two lines just add $c b_4,c b_3$.
Thus the left sides are multiplied by $c$ in
the unscaled slots. The same identity applies
at coincident arguments by first taking the
full incident polynomial. The two versions of
the curl keep the unit covariant central
difference and the division by four on the
two-spacing loop.

For a moving row in current units keep the
bare-end vectors $\mathsf w$ of Force as
reference data. In (4) there multiply the
whole expression by $c$ in the unscaled
variables. It suffices to bound (2) there
for $\alpha=Z_N$ or $Z_N$ times the bounded
ratio of third coordinates. These particular
prefactors are at most $P_N\sqrt M$ by
Modulus (3) of Mixing. At zero background
the full difference obeys Mixing (6).
Indeed use [FieldEq (7)–(11)](../overlap_adjoint_20261205/overlap_schedule_field_equations_dec26.md)
at $\bar w=9/2$ **before** the
$M^\epsilon$ simplification. In (8) there
the product for $Q_l,z_l$ is bounded by
$P_N H_l^{-3/2+\eta}$. For the coefficient
$r_l$ of (9), multiply the corresponding
bound at $i<l$ by
$C_\eta M_{i,l}^{1/2+\eta}$ and sum
$M_{i,l}^{-1+2\eta}$. This gives the same
power of $H_l$, allowing the fixed column
cost. Here $H_l=M_{l,N}$ and $\eta$
is arbitrarily small above a fixed level.
The startup for every indicated $D$ is
exactly Force §2. Therefore Mixing (7)
restores this difference too. It follows
that the actual moving representatives
including either clover agree on each
same measured assignment in the summed
sense of Measurements (1) with error at most
$$
        C e^{-c y^{1/40}}+C(1+y)^C E_N\rho .                      \tag{2}
$$
Both the original $Z_N G$ and the moving
column are retained as literal singletons.

For the **fixed** geometric physical coordinate
$V$ use Force (5) as its mass-degree-zero
part with all the prescribed coefficient
conversions. In positive mass degree apply
[Products §§1–3](products.md) to the physical
field and to the indicated difference $Q_N$
with $\alpha=c_3/\mathsf w(D)_3$ of Force (5).
Here $c_3$ denotes its physical vector component,
unrelated to $\sqrt{1-m}$. Use the upper
weight $9/2$ for that difference. Its estimate
at degree zero is exactly Rough (1) as verified
in Force §2. Thus the mixed proof applies.
In this physical-field prescription keep the
one possible new lower subtraction,
the current at order one specified by Products (4)
of the reference recursion. It is a local field
renormalization at nonzero mass. A general bound
$C_\epsilon M^{1/2+\epsilon}$ on this prefactor
would not justify dropping the subtraction.
This is distinct from the original moving
force just handled, for which no such
modification of a singleton is made. The
renormalized fixed-coordinate comparison now
obeys (2) by Force (3), Products (4) and
Measurements (1). This is the same fixed
continuum vector
$(\nabla_\mu F^{\mu\nu})\cdot\gamma_\nu X$
in the stated convention. A product of any
fixed number of either kind of comparison
follows by telescoping on its sublists.

## 3. Finite incidence changes and the two normalized remainders

Retain the same reference data of
[Transport (1)–(4)](../overlap_e08_same_source_coincidences_20261229/transport.md), using those
finite polynomial substitutions on the new
**actual** completed products. In particular the
two-root terms in its second prescription are
unchanged as maps on the physical test variables.
There is no new fit of a higher contact on
a moving vector. This is a triangular change
of scheme with identity singleton action.
All finite test costs are bounded as in
Transport §3. The plateaux for the incidences
are on the original variables, with all the
jets of the multipliers. The identity
[Agreement (6)](../overlap_e08_same_source_coincidences_20261229/agreement.md) includes the
derivatives on the masks even if a second
physical argument is identified with the first
in a contact. Apply the estimates above to
each resulting joint input and its actual
sublist. The same argument uses the site
tests of [Clover §§1–3](../overlap_e08_same_source_coincidences_20261229/clover.md), since
the long-stretch and local-site estimates
listed in Measurements §§2–4 are the ones
used there. On fixed supports the derivative
of a transport remains in its original place
and the inverse-link sign is unchanged.

For specificity denote the two converted equations
by $F_m,A_m$ and the full breaking by $B_m$,
including $Z_N$. Let $F,A,B$ denote the old
**stencils** on this same sea, and put
$D_F=F_m-cF$, $D_A'=A_m-cA$. The prime is a
name for this increment, not a derivative.
Then
$$
\begin{split}
  B_m &=cB+D_F-D_A',\\
  \mathcal R_{1,m}
      &= B_m+c((1-r_N)J_N^\sharp+J_N^\flat)
       =c\mathsf S+(q_N-1)A_m+D_F-q_N D_A',\\
  \mathcal R_{q_N,m}
      &=\mathcal R_{1,m}+(1-q_N)A_m
       =c\mathsf S+D_F-q_N D_A'.                                   \tag{3}
\end{split}
$$
Here $\mathsf S$ is exactly the sum of the six
reference brackets of
[Normalization (1)](../overlap_e08_same_source_coincidences_20261229/normalization.md), with
their full mass prescription. Each equality
is finite, before limits. The relative link
velocity in the last equality changes together
with its variation. It suffices to use the
actual unscaled current in the contact with
factor $c$, or one may use the prescribed
reference current, with additional error
$O(a\rho)$ times a bounded current.
The new terms in (3) are precisely the
two explicit soft changes of Mixing (1).
Apply (4) of Mixing to each, and the proof
of (7) there on the six reference brackets.
One obtains the two estimates of
[Normalization (2)](../overlap_e08_same_source_coincidences_20261229/normalization.md)
with the additional error
$C(1+y)^C E_N\rho$ even on the larger graph
in its second estimate. A failed entry obeys
(1). The finite substitution preceding (3)
preserves the estimates. In fact $\mathsf S$
has zero transfer and comparison as in
Normalization, and the explicit changes can
be kept as soft slots with zero comparison
in that substitution. For the exact relations
one can equally do the substitution on the
old stencil basis first, then adjoin the
linear changes of (3). This specifies the
contacts for all occurrences simultaneously.

Thus both conventions of Force §4, the
normalization and the unadjusted limiting
breaking and variation of Normalization §2
are retained. In particular the term
$Z_N cm\chi$ is estimated after its **full**
channel mixing, including sublists having
only one physical row. All new rates in
(1)–(3) vanish on the common diagonal by
imposing the corresponding finite lower
bounds at each plateau.
