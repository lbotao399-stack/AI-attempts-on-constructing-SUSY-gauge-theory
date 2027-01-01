# A microscopic Ward operation with a local variation on the test word

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Input tree 747e247c45d690b88a3ad44f001cd91c44c95351. Independent review pending.

The problem here is to extract an odd variation from a **given** renormalized
shell stencil in the presence of lattice breaking. We give two equivalent
representatives. The first is supported on the gauge collar and can be
iterated. The second differentiates only the interior test word and kills the
unit. It is a vector **density**, and its coefficients need not be local. The
single term left over is a flux with no interior word. None of these steps
requires nonsingular gluino propagators.

## 1. Finite regulator and signs

Use the [full measure](../overlap_adjoint_20261205/measure_and_chiral.md),
[gauge weight](../overlap_adjoint_20261205/gauge_weight.md) and
[four spin signs](../overlap_adjoint_20261205/overlap_spin_regulator_dec25.md)
of the massless adjoint SU(2) regulator, no background. Let
\[
 \rho_k={\bf1}_{\nu=4k}\prod_p W_\beta(U_p)
          \exp(\lambda^TCD\lambda/2)/Z_0,\qquad \rho=\sum_k\rho_k .
\]
Here $Z_0$ is the full zero-mass vacuum integral, $D=(1+\Gamma\operatorname{sign}H)/2$,
$\nu=\operatorname{Tr}\Gamma(1-D)$, and $C=\mathrm{spinJ}^{-1}\Gamma$.
Integrals below include probability Haar on all links and the original ordered
Berezin integral. The indicator is locally constant in an open gapped
neighborhood of the support. Use the smooth zero extension of the weighted
polynomial. This is legitimate at the collar even for repeated differentiations,
by smooth compact support inside the sign gap. No projection onto *exact
nullity* occurs.

For a commuting spinor profile $\eta$ with the four spin signs take
$V=b Q_\eta$ with a fixed scalar $b$ and the
[bare variation (11)–(14)](../overlap_adjoint_20261205/ward20_current_and_defect.md).
Write $V=\sum v_{e,a}X_{e,a}+\sum w_i d_i$ with left link fields
$X_{e,a}U_e=T_a U_e$, left odd derivatives $d_i$ and
\[
 v_{x\mu}^a=\frac{bg}{2}
 \left[\lambda_x^{aT}C\gamma_\mu\eta_x+
 (\operatorname{Ad}U_{x\mu})^{ab'}\lambda_{x+\mu}^{b'T}C\gamma_\mu\eta_{x+\mu}\right],
 \qquad w_x^a=\frac{2b}{g}\gamma(F_x^a)\eta_x .
\]
Both spinors crossing any seam have the same sign. The clover is periodic.
The divergence vanishes since $w$ is independent of $\lambda$ and the link
derivative contracts two indices of the antisymmetric structure tensor.
Consequently $\int V L=0$ for every smooth polynomial density $L$. This
applies to each component of either chirality separately.

Let $J$ be the odd *actual lattice representative* of the desired flux,
including its current coefficients, smearing and normalization. For example
the bare choice is $b=g$ and
$J=-\sum_{x,\mu}(\partial_\mu^c\eta_x)^TC S_\mu(x)$ with
$S_\mu=\sum_a\gamma(F^a)\gamma_\mu\lambda^a$.
For the physical application use the normalized combination of $S,T$ in
[Supercurrent, Theorem 4](../overlap_adjoint_20261205/overlap_supercurrent_separated_dec25.md)
with the sign of [Symmetry (1)](../overlap_adjoint_20261205/overlap_schedule_symmetry_dec26.md).
All coefficients are frozen in field differentiations. A change $J\mapsto
J+\delta J$ simply adds $\rho_k\delta J$ to the defect below.

## 2. Iteration on densities

Define
\[
 {\cal W}_a L=V_a L+J_a L,\quad
 R_{a,k}={\cal W}_a\rho_k,\qquad
 {\cal W}_a(\rho_k A)=\rho_k V_a A+R_{a,k} A .                     \tag{1}
\]
In particular the complete defect for $G_k={\bf1}_{\nu=4k}\prod W_\beta/Z_0$
and $E=\lambda^TCD\lambda/2$ is
\[
 R_k=e^E\left\{\sum v_{e,a}X_{e,a}G_k+
 G_k\left[J+w^T CD\lambda+
 \frac12\sum v_{e,a}\lambda^T C(X_{e,a}D)\lambda\right]\right\}.   \tag{2}
\]
All odd factors are on the indicated side. In the bare example this is the
negative weighted breaking of (19) of the bare variation. Equation (2)
includes the derivative of the convolution collar as well as that of the
Wilson factor. One can evaluate $XD$ by differentiating the two spectral
projectors of $H$ on contours separating its positive and negative spectrum,
using $(z-H)^{-1}(XH)(z-H)^{-1}$ in the projector integrals.
There is no inverse of $D$. Keeping the exponential polynomial includes all
extra zero modes. In particular $V\rho_k$ need not vanish where the
source-free Pfaffian vanishes.

For homogeneous $A$ and any spectator $B$ one obtains exactly
\[
 \int J\rho_k AB
 =\int \left[\rho_k(V A)B+(-1)^{|A|}\rho_k A(V B)+R_k AB\right].   \tag{3}
\]
This follows from integrating (1) on $AB$. It also follows that for any two
profiles, including intersecting profiles,
\[
 \{{\cal W}_a,{\cal W}_b\}
 =\{V_a,V_b\}+M_{V_a J_b+V_b J_a},\qquad
 \int {\cal W}_a{\cal W}_b L=\int (J_aJ_b+V_bJ_a)L .              \tag{4}
\]
$M$ denotes multiplication. The second identity uses
$V_b(J_a L)=(V_b J_a)L-J_a V_b L$. Thus the integrated anticommutator
has no second gauge-weight derivative. The unintegrated even vector field
acts on $\lambda$ by $V_a w_b+V_b w_a$, and on a link by
$(V_a v_b+V_b v_a-v_bv_a-v_av_b)U$ in matrix notation. All the terms
can be evaluated on the displayed stencils.

More generally, put $P_0=1$ and for an ordered list of profiles set
\[
 P_j=P_{j-1}J_j+(-1)^j V_j P_{j-1}.
\]
Then $\int{\cal W}_1\cdots{\cal W}_s L=\int P_s L$. Induct on the
operators moved across the integral, using parity $j-1$ of $P_{j-1}$.
This handles all current-current incidences. For shells ordered outside
to inside, if each later variation misses every earlier current, $P_s$
is just the ordered product. Formula (4) does not assert lattice
nilpotence. In particular two shells in reversed order can have different
variation contacts.

## 3. A first-order representative with the interior unit removed

Let $I$ contain the link and spin coordinates differentiated by $V$,
using whole sites of twelve odd coordinates. Write $\pi$ for integration
over these variables, and $r$ for the marginal of $\rho$ on $I$ obtained
by integrating the exterior. Even dimensions make the product orientation
unambiguous, with internal variables ordered first in the product frame.
Thus $\pi r=1$. This uses the full marginal even when $k\ne0$.
More generally take any even smooth $r$ depending just on $I$ with $\pi r=1$.
Set
\[
 D_k^I=R_k-r\,\pi R_k,\qquad \pi R_k=\pi(J\rho_k).
\]
The last identity follows by interior integration by parts, holding every
exterior coordinate fixed. The divergence computation in §1 is unchanged.
There is no division by a conditional density.

**Proposition.** There is an explicit odd first-order variation with density
coefficients $K_k$ on $I$ alone as differentiation directions, such that
for every interior word $A$ and exterior word $B$
\[
 \boxed{\quad\int (K_k A)B
 =\int J\rho_k AB-\chi(A)\int J\rho_k B,\qquad \chi(A)=\pi(r A).\quad} \tag{5}
\]
The same $K_k$ works for every $A,B$ and every combination of gauge and
fermion letters, even at coincidence. Only the probe with the interior
unit is subtracted. With the specified marginal $\chi(A)=\omega(A)$.
For another $r$ the change in (5) is exactly the change in the scalar
subtraction. On polynomials involving exterior variables one still has
$\int K_k F=\int (J\rho_k-r\pi R_k)F$. In particular use both terms of
the graded product rule if a nominal spectator depends on $I$.

*Proof.* Decompose $D_k^I=\sum_{j=0}^m D_j$ in internal Grassmann degree,
$m$ the number of internal odd variables. Define the correction
\[
 H_i=-\sum_{j<m}\lambda_i D_j/(m-j),\qquad
 H_{e,a}=X_{e,a}\Delta_I^{-1}D_m,\qquad
 \Delta_I=-\sum_{e\in I,a}X_{e,a}^2 .
\]
The inverse is only the scalar Laplace inverse on the product of the
internal SU(2) links on mean-zero coefficients. The top coefficient has
mean zero by $\pi D_k^I=0$. For zero links it is identically zero.
For positive link count the product is compact and connected, so expanding
in matrix coefficients gives a positive sum of Casimirs on each nonconstant
mode. Smoothness of the solution follows by elliptic regularity.
There is no lattice gauge fixing in this construction.

Since $\sum_i d_i\lambda_i$ as a composition is $m$ minus the degree
operator, one has
\[
 -\sum d_i H_i-\sum X_{e,a}H_{e,a}=D_k^I .
\]
The $H_i$ are even and the $H_{e,a}$ odd. Consequently the odd variation
\[
 K_k=\rho_k V+\sum H_i d_i+\sum H_{e,a}X_{e,a}                      \tag{6}
\]
has the ordinary graded product rule with density coefficients. Integrate
by parts once, obtaining $\int K_k F=\int(-V\rho_k+D_k^I)F$.
This is the asserted identity. If $A$ is odd its scalar integral is zero.
If even it crosses $\pi R_k$ with positive sign. This proves (5).

The group inverse in (6) can spread a coefficient outside the admitted
collar. It acts on the globally extended **density**, never on a sign kernel
at an inadmissible link. The paired answer depends only on the original
test and the chosen subtraction as in (5). Use (1)–(4) for iterations,
without interpreting $K_k$ as a velocity divided by the regulator
density. Symmetry averaging of (6) is possible for invariant coordinate
sets because the degree operator and the product Casimir are invariant.

## 4. Which limit this represents

Sum (5) over $k$. For any selected sequence of disjoint local stencils
representing a convergent separated field and test, the correction is exactly
$\omega(A)\omega(JB)$. It tends to zero if the first factor stays bounded
and the second tends to zero. The latter is precisely separated current
conservation on an empty interior. In particular, on the hypotheses of
[Symmetry, Lemma 1 and Theorems 1–2](../overlap_adjoint_20261205/overlap_schedule_symmetry_dec26.md)
with zero energy, this yields the physical action on the separated quotient
in the ordered limits. No limit of $H$ by itself is needed for that statement.
For a nonsupported representative one must also control the $K_k B$ term
or first justify localization. The argument gives neither separate
conservation in each sector nor the analytic hypotheses of Symmetry.
It does not determine the magnitude of a lowering coefficient.
