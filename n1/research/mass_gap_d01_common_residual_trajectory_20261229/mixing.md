# The massive equations and the last possible one-field counterterm

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap D01.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/3440473a3b3fde16615456e17d7ae9a1840252b9).

The two operations that cost a power at the microscopic end
are the explicit change of the breaking and the collision of
a background mass with an equation. Both must be estimated.
Throughout use [Trajectory](trajectory.md) and the fixed
physical periods, test norms, signs, order, weights and
counterterm rule in [Products](products.md). We shall show
that the **original single equation and each original
breaking part can be kept**, and bound the larger contact
lists in the same statement. Constants refer to these data
and the fixed terminal plateau.

## 1. The finite polynomial

Use [Coefficients (1)–(3)](../overlap_adjoint_20261205/overlap_local_ward_coefficients_dec28.md)
with $CD_m$ in the positive exponential and $C\mathcal X D_m$
in (3). The transformation of the original variables is
unchanged. In particular the two multipliers after the
current normalization are $2Z_N/(h_Nt_N)$ on the clover
shift and $Z_Ng_0^2/(2h_Nt_N)$ on the sum of the two
endpoint bilinears. Integrate before dividing. The
Berezin derivative of a polynomial and the Haar derivative
of the whole density are the identities on this regulator.
The velocity has zero Haar divergence, using the respective
left and right frames. Keep the differentiated collar with
its own weight as in
[Startup (1)–(3)](../overlap_adjoint_20261205/overlap_breaking_multiple_start_dec28.md).
The differentiation of the antisymmetric matrix contributes
two slots **first** in the minor including when all
unmarked positions are subsequently saturated.

Here are the centered **single** rows. Put $c=\sqrt{1-m}$.
Omit the common $Z_N$ in the next formulas. Include both
charges in [Super (9),(9a)](../overlap_adjoint_20261205/overlap_supercurrent_separated_dec25.md)
with the couplings of Coefficients. Write
$\mathcal E_2=G+K+R$ for the gauge force, differentiated
kernel cubic and two one-slot corrections there, all with
the divisor $h_Nt_N$. Thus $K$ contains
$g_0^2 X^a X^TC(\mathcal X^a_\nu D)X/4$ with its
$\gamma_\nu$ and $R$ contains
$$
 \frac{g_0^2}2\gamma_\nu
 \left(\tfrac12\operatorname{Tr}(\mathcal X^a_\nu D)X^a-
        ((\mathcal X^a_\nu D)X)^a\right).
$$
The cubic is in field order. Put
$\chi=2\gamma(F)\cdot X/(h_Nt_N)$, with the clover
of Coefficients. Then on the unscaled $U_m\Psi$,
$$
\begin{split}
 \mathcal E_1(m)&=c\{(1-m)\mathcal E_1+m\chi\},\\
 \mathcal E_2(m)&=cG+c^5K+c^3R,\qquad O_1(m)=cO_1,\\
 b_i(m)&=c b_i\quad(1\le i\le4),\\
 b_5(m)&=c b_5+cm(\chi-\mathcal E_1),\\
 b_6(m)&=c b_6+cm\{(2-m)K+R\},\\
 \sum_i b_i(m)&=\mathcal E_1(m)-\mathcal E_2(m)-O_1(m).
                                                                    \tag{1}
\end{split}
$$
Indeed [Source (1)](../mass_gap_d01_vanishing_sea_mass_20261229/source.md) leaves the
unit contraction unchanged. Every free original slot
contributes $c$. A differentiated kernel contributes
$c^2$ independently of the slot count. With an
internal contraction one free slot remains. The sign
of the last change in (1) follows from the **negative**
response in the breaking. In particular the explicit
term is $cm\chi$, in the convention with $2$ included
in $\chi$.

These statements also give the polarized first
variations needed below. Let $P_\pm$ be the spin
projectors and let $A=\sum m_\sigma P_\sigma$,
$S=\sum\sqrt{1-m_\sigma}P_\sigma$. For this auxiliary
calculation use
$$
       D_A=1-S(1-D)S,\quad
       \mathcal X D_A=S(\mathcal X D)S .
$$
Replace each free slot by $SX$, keep the internal
unit contractions, use the indicated kernels, and put
$U_A=\exp(-X^TCA X/2)$ on the ket. This is the two-variable
version of the same rule. To check it, $CP_\sigma=P_\sigma^TC$
and the unscaled centered covariance times $C$ is
$[1-(1-D)(1-A)]^{-1}(1-D)$, by addition of the quadratic
form to the Gaussian with covariance $(1-D)D^{-1}C^{-1}$.
Sandwiching by $S$ and adding 1 gives $D_A^{-1}$ by
multiplication. The relative Pfaffian has square
$\det(1+(1-D)D^{-1}A)$ and constant one at zero
perturbation, since
$\det D_A=\det(D+(1-D)A)$.
For a direct check at singular $D$ first start at
$D_\delta=1-(1-\delta)(1-D)$, $\delta>0$.
Use the centered unscaled functional obtained from its
original minor by removing the unit Gaussian. This
functional is polynomial in the entries of $D_\delta$.
The argument above applies near zero perturbation. All
coefficients extend at $\delta=0$ by the same polynomial
and the analytic square roots at zero. This justifies
the undivided identity on every rank. In this calculation
the extra first-order entries in either equation are
$a$ times bounded odd localized stencils in the
physical parameter $m_\sigma/a$. They include spin
projections on the forces if the endpoint slot is
changed. A projected force here and below is a
weighted entry in the sense of Startup.

Internal contractions give (1). External contractions
between different insertions are handled by the
entire unit exponential, exactly as in
[Coefficients §1](../overlap_adjoint_20261205/overlap_local_ward_coefficients_dec28.md).
In particular the centered product of equations is
not the pointwise product in the original variables.
The inverse conversion gives the incident triangles
with the original force and operator derivatives.
No diagonal action on a measured argument is
inferred by continuity from disjoint supports.

## 2. Propagation of an explicit soft row

Write $x_l=m_l^*$, $M=x_N$ and $M_{i,j}=x_j/x_i$.
In the odd sector of weight $7/2$ let $A_{i,j}$ be
the ordered transport of readings from $j$ down to $i$,
**including** $L^4$ children at every step. Write $r$
for a fixed eligible reference. By
[Columns (4)–(8)](../overlap_adjoint_20261205/overlap_schedule_columns_dec26.md) and
[Matching (1)–(2),(5)–(6)](../overlap_adjoint_20261205/overlap_current_comparison_matching_dec26.md),
for any small $\eta>0$,
$$
\begin{split}
 \|A_{i,j}^{-1}\|&\le C_\eta M_{i,j}^{-1/2+\eta},\\
 \|A_{r,N}\|&\le E_N\sqrt M,\\
 \|A_{l,N}\|&\le E_N\sqrt M\,x_l^{-1/2+\eta},\\
 \|A_{r,j}\|&\le E_N\sqrt{x_j}\,M_{j,N}^{\eta}.
                                                                    \tag{2}
\end{split}
$$
For the second inequality, the raw realization of
a reading at $r$ is the matrix $a^4 C^2$ on the
24 clover–gluino fields, up to a fixed reference
conversion. Its inverse has norm at most
$E_N a^{-1/2}$ by
[Transport (1)](../mass_gap_d01_vanishing_sea_mass_20261229/transport.md), since
$(C^2)^{-1}=U_{d,N}(C^1)^{-1}$.
The raw factors at the top, including $h_N,t_N$
and their inverses, cost only $P_N$. The first
finitely many changes of reference have bounded
matrices and inverses. This gives the claim in
reading units. For the last two inequalities use
$A_{l,N}=A_{r,l}^{-1}A_{r,N}$ and
$A_{r,j}=A_{r,N}A_{j,N}^{-1}$. In particular we
do not estimate the whole forward product by
$M^{1/2+\eta}$.

At the bare end each explicit correction in (1),
including its multiplier, costs at most
$$
          P_N |m|\sqrt M\le P_N\rho/\sqrt M                         \tag{3}
$$
by [Modulus (3)](../overlap_adjoint_20261205/overlap_absolute_modulus_dec27.md).
The unscaled stencils have polynomial costs. For $D$
and its first derivative use the localization with
recorded paths of [Super §4](../overlap_adjoint_20261205/overlap_supercurrent_separated_dec25.md).
For a force use Startup (5) at the first step, increasing
$P_N$ by that step's fixed powers, including its $L$
powers if needed. The weighted force is not bounded
by taking the supremum of its logarithmic derivative.
The same proof works for the polarized derivatives
with the factor $\rho$ included.

For clarity start a bounded unit odd stencil at $N$.
Take the full $7/2$ reading $p_N$ and call the remainder
$Q_N$. Carry a zero-reading remainder downward by the
first three lines of
[the product recursion (4)](../overlap_adjoint_20261205/overlap_schedule_products_dec26.md)
with only the linear term. The induced reading $z_i$
and $Q_i$ are bounded by
$C_\eta M_{i,N}^{-1/2+\eta}$, allowing a top polynomial.
Indeed [Columns (3)](../overlap_adjoint_20261205/overlap_schedule_columns_dec26.md) gives
$L^{4-9/2}$ times the step constant, and the projection
and column cost fit the $\eta$ allowance above a fixed
level. Only finitely many lower steps remain. The
complete reading at $l$ is
$$
          A_{l,N}\left(p_N+\sum_{l\le i<N}A_{i,N}^{-1}z_i\right).
$$
The sum in parentheses costs at most a polynomial
by summing $M_{i,N}^{-1+2\eta}$. After (3) this gives,
including the remainders, the **per-anchor** estimate
$$
           E_N\rho\, x_l^{-1/2+\eta}.                              \tag{4}
$$
It also holds for the finitely many levels below $r$.
The full sum costs the corresponding volume only
at the fixed stop. Thus the explicit additions can
be entered as labels of weight $7/2$ with a vanishing
factor. This includes $Z_Ncm\chi$ with every current
that can mix with it, even without resolving it
into the sharp and trace directions.

## 3. Which subtractions can alter a single equation?

Use the expansion of
[Rows (1)–(4)](../overlap_adjoint_20261205/overlap_breaking_multiple_rows_dec28.md) and
[Several §§1–2](../overlap_adjoint_20261205/overlap_breaking_multiple_products_dec28.md).
The $\mathcal E_i$ in this section denote the zero-mass
**stencils** on the perturbed ket, before (1).
For an equation of upper weight $9/2$ and one mass
the product weight is $7/2$. With two or more
masses it is at most $5/2$. There is never a
singleton scalar by parity. Thus the only possible
new one-field counterterm is a vector in the 24
orientations at order one, with **no derivative**
on either test. Indeed the same statement applies
to each term of Rows (3) which has that upper weight.
A term which is already a current with a derivative
on the **profile** is treated at $7/2$ with the
differentiated profile, as in Several. It has no such
subtraction. This applies also to the new terms of
§2. The bounded coefficients of the expansion can
be kept outside the operations, including
the coefficient of $O(V_N)$ as bounded in
[Several §§4–5](../overlap_adjoint_20261205/overlap_breaking_multiple_products_dec28.md).

Call the resulting one-field counterterm of
$Z_N\mathcal E_i$ in reference coordinates
$O^2(v_{i,N};f)$, including the mass parameter
in $v_{i,N}$, with the sign with which it is
**added** in [Products §1](products.md). This notation
is exact at the cutoff. The last part of
[the product construction §2](../overlap_adjoint_20261205/overlap_schedule_products_dec26.md)
gives the same starting coefficient in every root
frame, since the mass is a constant section. The
only allowed bare odd stencil at this weight is
clover times one slot. Change between the fixed
references by the invertible one-field map. There
are no singleton numerical corrections. Summation
by parts gives the same statement for a combination
written with rooted differences. Even if a choice
of differences changes the subtraction, the sum
with no subtraction gives exactly the original
single stencil.

We claim, for either spin projection of the mass
or the equal-mass direction,
$$
                      |v_{i,N}|\le E_N \rho
                      \qquad(i=1,2).                               \tag{5}
$$
Use the separated tests of
[Matching §§2–3](../overlap_adjoint_20261205/overlap_current_comparison_matching_dec26.md).
Use the prescribed profile on the equation and a
reflected $O^2(w;g)$ on its opposite side, exchanging
and conjugating the profiles if necessary. Choose
the finite set of 24 basis vectors $w$. Use the
notation $[\,\cdot\,]_1$ for the first coefficient
in the chosen background parameter, times $\rho$.
At zero mass the raw test for $O^2$ has one original
slot with the same coefficient. Its internal
conversion at nonzero mass uses the free factor
$S$ of §1. The change of this factor costs
$O(a\rho)$ times a projected test. Even with a
change of coordinates this costs at most
$E_N a\rho$, by Transport (1) and Matching (2),(6).

For the product of the two **original** insertions
each equation separately has expectation zero at
every small perturbation, before normalization.
For $\mathcal E_1$ take the Berezin derivative of
the test times the exponential. For $\mathcal E_2$
differentiate the full gauge density with its two
velocities. Neither derivative hits the test,
because the sites and the links in its clovers
are at positive distance. The latter identity
uses also the velocity divergence in §1.
On passing to centered slots the terms with a
unit contraction **across** this separation have
first coefficient bounded by
$C_d\rho\,a^{-C}e^{-c_d/a}$.
Indeed a contracted endpoint at that distance
requires a tail of $D$ or a differentiated path of
$D$ connecting to that endpoint. Apply
[Contacts §§3–4](../overlap_adjoint_20261205/overlap_composite_contacts_dec25.md).
In computing the first coefficient one extra
signed pair at any fine site is allowed. Its
sum has only $O_d(a^{-4})$ choices and fixed
additional degree in Contacts (5). The derivative
of a kernel or of the free factors has the same
path bound. The velocity times the gauge force
itself cannot have a distant contraction. In
particular there is no division by a pointwise
Pfaffian in this argument. The vacuum derivative
at zero is zero by charge, or one can differentiate
the whole normalized identity including its
exponentially small cross terms.

It follows that the first coefficient for the
**uncorrected centered product** of the zero-mass
equation stencil and the zero-mass test, on the
changed sea, is at most $E_N\rho$. Here the explicit
row derivatives just removed are bounded by (4),
and the differentiated test by the preceding
estimate and the zero-order bounds of Several.
At this step all products are between separated
supports. Their local counterterms spanning those
supports vanish, including lifted diagonal jets.

Now compute the first coefficient by
[Products (2),(4)](products.md) **with** the
new subtractions. It too is at most $E_N\rho$.
The test together with the mass has weight $5/2$
and odd parity, hence contributes no subtraction.
The only possible difference between the two
answers is
$$
             G^2_{d,N}(w,v_{i,N}).
$$
In particular one must not infer (5) from the
bound on the subtracted product alone. By
Matching (5)–(6) and the bound there on the
Hermitian part,
$c_d |v|^2\le\operatorname{Re}G^2_{d,N}(v,v)$.
The 24 tests and Cauchy–Schwarz therefore prove
(5). We may discard finitely many periods and
start the depths at their specified onsets, just
as in that result. No derivative in a coupling,
or in the chosen $v_{i,N}$, was taken.

## 4. Each regulator part

For $Z_N b_i$ use the last line of Rows (3).
The gauge-equation term is covered by (5),
since $e_N^i$ is bounded. The current $P_i$
on the **positive** differentiated profile
has no order-one subtraction by the weight
argument in §3. Consider the bracket
$$
       W_i=Z_N\Delta_N^i+
                    Z_N(b_i^{(+)}-e_N^i\mathcal E_2^{(+)}).
$$
Here is the precision of its distance gain that
will be useful. For some $\delta>0$ one has
$$
       |(W_i)_j|\le P_N\sqrt{x_j}\,M_{j,N}^{-\delta}.              \tag{6}
$$
A bound with $x_j^{1/2+\epsilon}$ on the right
would lose a power at the upper end and would
not suffice. To see (6), for the negative and
the zero-reading part of the positive channel
use the product in
[Breaking (10)](../overlap_adjoint_20261205/overlap_schedule_breaking_dec26.md) and
[Parts §2](../overlap_adjoint_20261205/overlap_schedule_regulator_parts_dec27.md)
before the bound (12) there. Insert **Modulus (3)**
and the top weight bounds instead. This gives
$P_N\sqrt M\,M_{j,N}^{-3/2+\eta}$, also for the
displaced profile in Parts. In bounding the
product use $C_{J_i}\le L_i^\eta$ above a fixed
level by Breaking (1), with a fixed constant
for the lower interval. The initial $C_{J_N}$
is fixed on the plateau. For the remaining
positive reading, Breaking (16a) gives at most
$$
 P_N\sqrt M\,M_{j,N}^{1/2+\eta}M^{-2+2\epsilon_1+2\eta}
 \le P_N\sqrt{x_j}\,M_{j,N}^{-1+2\epsilon_1+3\eta}.
$$
The two positive equations obey this separately
as in Rows §1. Take for instance
$\epsilon_1,\eta\le1/100$, $\delta=1/2$.
At the top the weighted first operation of
Startup (5) has the allowed polynomial cost.
Thus (6) holds for the whole difference with
its indicated placement.

For this bracket run the first mixed coefficient
downward with no counterterm initially and
bound the eventual counterterm in reference
units. The forcing at step $j$ has cost at most
$$
       P_N \rho\, x_j^{-1/2} M_{j,N}^{-\delta},
$$
by one hit with [Products (1)](products.md),
(6) and the fixed step polynomial. The shift
of an index through one ratio only costs a
plateau constant. Its immediate projection
goes to $r$ by $A_{r,j}$ in (2). Its successive
zero-reading outputs at $i<j$ before projection
cost at most $C_\eta M_{i,j}^{-1/2+\eta}$ times
this forcing, by the same calculation as in
§2. Thus summing *all* readings at $r$ costs at most
$$
   E_N\rho\sum_{j=r}^{N}M_{j,N}^{-\delta+\eta}
                   \sum_{i=r}^j M_{i,j}^{-1+2\eta}
      \ \le\ E'_N\rho .                                             \tag{7}
$$
The upward term of the product rule precisely
cancels these readings. Converting it to the
fixed physical basis costs a fixed factor.
This proves the analogue of (5) for each part,
including the two chiralities and the kinetic
and overlap terms individually.

## 5. Restoring the original singletons

For each single row undo its order-one subtraction
by adding the opposite current as a physical
label with the **same external variable**. Apply
the entire prescription of [Products](products.md)
to this substitution by multilinearity. This
operation includes the products of the added label
with all the remaining labels and their jets.
Because of square zero it occurs at most once
per replaced position. The added current has
no further single-field or numerical mass
subtraction. Thus this procedure restores
exactly the original singleton at finite cutoff,
and differs in the completed products by at most
$E_N\rho$ by (5),(7) and the finite product bounds.
The new soft terms in (1) use (4) the same way.
The inverse triangular rule now specifies their
actual contacts with the other positions. It
determines, in particular, the corresponding
lower-dimensional field and numerical terms
if one starts with a raw word.

It follows for arbitrary fixed orders on the
physical list, with the **same normalized sea**
at every position, that the change of the complete
coefficient at a fixed stop is $O(E_N\rho)$.
This holds also for the logarithmic mass
derivative of the change. One uses the finite
linear combinations in (1), the polydisk
bounds of Products, and the linear coefficients
just restored. This last statement concerns
connected mass differentiation, including
differentiation of the prescribed local terms.
It does not bound the individual unsubtracted
power divergences. In particular all limits
in [Several (1)](../overlap_adjoint_20261205/overlap_breaking_multiple_products_dec28.md)
and their signs are unchanged. The measured
argument is given in [Measurements](measured.md).
