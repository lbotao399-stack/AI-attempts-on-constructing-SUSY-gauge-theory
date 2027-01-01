# A pure chiral source through all partial diagonals

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Input tree 747e247c45d690b88a3ad44f001cd91c44c95351. Independent review pending.

We compute the response to *one chirality* in a specified completed
product of the AP theory. A consequence is a sequence of observables
of the **unsubtracted** signed lattice integrals. They use overlapping
profiles, including one identical profile at every insertion. No
uniform estimate for a growing torus is used.

Use the zero-energy, massless, trivial-background selection. Assume
the common-schedule estimates behind the results cited below, on the
same sequence, including the comparison of older and newer fields.
This is a conditional consequence of that physical construction. We
do not assume nonvanishing of the chiral square.

## 1. The contact that could invalidate the Ward argument

In this note use the unreflected convention of
[Algebra](../overlap_adjoint_20261205/overlap_supercharge_algebra_dec25.md).
The bilinear is $\varphi=\mathsf M_+$ with
$\bar{\mathsf q}_{\dot\alpha}\varphi=0$ and
$\mathsf q_\beta\varphi=\Lambda_\beta$. Write $a>0$ for the
translation coefficient and $\bar r\ne0$ for the current coefficient.
The reflected version exchanges the two index signs. Use the low
products $T^*$ of [Pair contact, Theorems 2–3](../overlap_adjoint_20261205/overlap_schedule_pair_contact_dec27.md)
with the number-free divergences at $e=0$. The change from the
common schedule is admissible as defined there.

**Proposition.** In this prescription the distribution
\[
            G_m(x_1,\ldots,x_m)=\omega(T^*(\varphi(x_1)\cdots
                                                 \varphi(x_m)))
\]
is constant on the entire configuration space, with no distribution
supported on any partial diagonal.

**Proof.** Use one $\bar J_{\beta\dot\beta\dot\alpha}$ inside the
completed product and $m-1$ copies of $\chi=\bar r\,\varphi$. Insert
the divergence of another $\bar J$ with a profile equal to one on a
neighborhood of all these supports. The exterior flux has zero
vacuum reading by [Outer (4)](../overlap_adjoint_20261205/overlap_full_action_outer_dec26.md).
This applies to $T^*$ by linearity on its finite local replacements.
Read the right hand side of Pair contact (4) with its Theorem 3.

* A single $\chi$ has zero variation. There is no derivative of the
  enclosing profile on the plateau.
* In [Current contacts (13)](../overlap_adjoint_20261205/overlap_current_contacts_dec26.md)
  the field-valued contact for two dotted currents and a scalar
  bilinear occurs for $\bar\chi$, **not** for $\chi$. It is important
  to check this coefficient. The dimension bound by itself would
  allow a neutral dimension-three $R_\mu$ on this incidence.
* A pair of bilinears produces no field contact here. The nonzero
  ternary contacts require three interior currents. The numerical
  terms are absent by the choice of $T^*$. Thus the only term
  remaining is the variation of the interior current.

Antisymmetrize its two dotted indices. In the conventions of
Algebra (13)–(17),
\[
 \bar J_{\beta[\dot\beta\dot\alpha]}
       =\bar r\,\epsilon_{\dot\alpha\dot\beta}\Lambda_\beta,\qquad
 \bar{\mathsf q}_{\dot\gamma}\Lambda_\beta
       =a\,\partial_{\beta\dot\gamma}\varphi .
\]
The first equality is between the dimension-$7/2$ fields, where
there is no null vector. For the second use the single-current
**contact rule** of Current contacts (3) and its mirror, with the
same-chirality flux and the field derivative encoded by minus the
total symbol as in §1 there. In particular when the exterior symbol
is zero the derivative acts on the profile of the one interior
current. This avoids substituting an arbitrary separated equality
modulo a dimension-four null inside a product. Equivalently use
the same-current formula in the proof of Algebra (17) and
antisymmetrize. The coefficient is
$a\bar r\,\epsilon_{\dot\alpha\dot\beta}$, with the common profile
sign. Choose the two antisymmetrized indices distinct.

It follows that every first-position derivative of $G_m$ is zero
on arbitrary compact smooth tests. Indeed the four spin derivatives
span the translation directions, and one can enclose every compact
test by a plateau. Products of tests suffice by continuity of
completed distributions. By symmetry the assertion holds separately
for all positions. A distribution killed by every first derivative
on $\mathbb R^{4m}$ is constant. This proves the proposition.

## 2. The constants and the common subtraction

Put $\xi=\omega(\varphi(x)\varphi(y))$ for $x\ne y$. Then for a
smooth compactly supported source $J$ the following is an equality
of formal power series in the source, coefficient by coefficient,
\[
       Z_*(J)=\omega\big(T^*\exp(\varphi(J))\big)
          =\sum_{k\ge0}\frac{\xi^k}{(2k)!}
                     \left(\int J\right)^{2k}.                       \tag{1}
\]
Indeed odd constants vanish by charge modulo four on the separated
locus. For an even constant hold the other points separated and
send a single averaged pair to coincidence using
[Ring (3)](../overlap_adjoint_20261205/overlap_chiral_ring_relation_dec27.md).
The exact term has zero reading against the other chiral factors
by the separated Ward identity. Its primitive may depend on the
radius. The error tends to zero. Thus $G_m=\xi G_{m-2}$ as numbers,
and §1 gives the distributional identity. The scalar formal series
is often denoted by $\cosh(\sqrt{\xi}\int J)$. No branch choice
enters the coefficients.

For the original common-schedule completion $T$, or any admissible
charge-preserving change, one therefore has
\[
     \log Z_T(J)=\log Z_*(J)+U_2(J)+U_4(J).                            \tag{2}
\]
In fact the local replacement of $m\ge2$ bilinears by a field of
weight $w$ with a total of $t$ derivatives requires $w+t\le4-m$ by
[Null operators, Proposition 1](../overlap_adjoint_20261205/overlap_schedule_null_operators_dec26.md).
There is no positive-weight field below three. The only replacements
are numbers, and odd ones are excluded by charge. They exponentiate
by the set-partition formula, or one can restrict the change of
sources of that proposition to the one chiral line. $U_2$ has at
most two derivatives and $U_4$ none. In a translation and proper
signed-permutation invariant scheme, integration by parts gives
\[
 U_2(J)=a_2\int J^2+b_2\int\sum_\mu(\partial_\mu J)^2,\qquad
 U_4(J)=a_4\int J^4 .
\]
The constants depend on the product. The formula for the logarithm
is essential. A quadratic local term in the logarithm can change an
arbitrarily high ordinary moment.

## 3. The observable before scalar subtraction

Fix a real smooth compact profile $f$ in physical coordinates. At
each cutoff and period use the pure moving linear calibration $z$
of [the charged insertion §1](../overlap_adjoint_20261205/overlap_np_charged_saturation_continuum_target_dec26.md)
and its field-order prescription. Write
\[
 \begin{split}
 A_k(f)&=\frac{z^{2k}}{(2k)!}
          \omega_k\!\left(\mathsf M_+(f)^{2k}\right),\\
 B_f(t)&=1+\sum_{k\ge1} A_k(f)t^{2k},\qquad
                L_k(f)=[t^{2k}]\log B_f(t).
 \end{split} \tag{3}
\]
Here $\mathsf M_+(f)$ in the cutoff formula denotes the sum of the
**unscaled** pure fine marks with sampled profile. $\omega_k$ is
restricted to $\nu=4k$ in the original full massless vacuum units.
There is no separate sector denominator. All positions, including
repetitions, are summed. In (3) the power means the polarized
centered product of the fine letters. On this sector all deletions
vanish by saturation and the ordinary highest-degree polynomial
gives the same answer. The ordered field conversion on $4k$ slots
has phase one. By [the signed projection](signed-charge.md) the
formal series is exactly the pure linear-source reading before
scalar subtraction. Equivalently use the mixed Moore coefficients
of [the sector formula §1](sectors.md). At the constant profile on
the whole lattice $A_k(1)=z^{2k}R_k/R_0$ with the conventions of
[the vacuum-angle measurement](../overlap_adjoint_20261205/theta_response_dec29/vacuum.md).

**Theorem.** For every fixed $k\ge3$,
\[
 \boxed{\qquad
    \lim_{d\to\infty}\lim_{N\to\infty} L_k(f)
      = [t^{2k}]\log\cosh t\ \cdot\
                 \xi^k\left(\int f\right)^{2k}.
       \qquad}                                                       \tag{4}
\]
Use the selected subsequences. In particular, putting $F=\int f$,
\[
 \begin{array}{rl}
 A_3-A_1 A_2+A_1^3/3 &\longrightarrow \xi^3 F^6/45,\\[2pt]
 A_4-A_1 A_3-A_2^2/2+A_1^2 A_2-A_1^4/4
                  &\longrightarrow -17\,\xi^4 F^8/2520 .
 \end{array}                                                        \tag{5}
\]
The combinations on the left must be formed **before taking any
limit**. Individual terms can have much larger scalar contributions.

**Proof.** At each common cutoff realize the calibrated pure mark
as a single dimension-three common-schedule column. To justify this
step use [Older fields §§3–4](../overlap_adjoint_20261205/overlap_schedule_older_fields_dec26.md).
At weight three both stencils are on-site bilinears. Reading their
values on constant spinors is injective on this six-dimensional
space and the bare inverse matrices are invertible. There is no
difference with zero readings to propagate in (5) there. Concretely
use the inverse common bare matrix on the desired older bare column.
The lift is then identical, including the quadrature, up to singleton
numbers. The comparison on this subspace has no null component by
(7) there. By Theorem 2 of that note and convergence of the finite
moving vector of [Witness (15)](../overlap_adjoint_20261205/overlap_running_witness_dec25.md),
the resulting reference vector tends to the prescribed $\varphi$.
The same conclusion follows by measuring the two descriptions
against a nonsingular minor of separated bilinear tests. This
argument does not require the common reference vector itself to
be a pure microscopic chirality.

Now use [Products (3)–(5),(8)](../overlap_adjoint_20261205/overlap_schedule_products_dec26.md)
at the **finite** common regulator. For a subset of $m\ge2$
bilinears the available weight is $4-m<3$. Thus the initial
higher array $\mathcal D_T[v_T]$ is zero on every such subset.
Only scalar subtractions occur and for $m>4$ the scalar Taylor
order is negative, so there is no scalar subtraction either.
Use also the final averaging of numerical terms in
[Translations (5)](../overlap_adjoint_20261205/overlap_schedule_translations_dec26.md).
It acts on each coefficient of the logarithm, preserves the
diagonal and the order, and introduces no terms on larger subsets.
Consequently the finite completed series differs from (3) by an
exponential of a polynomial of degree at most four with zero
constant. This remains true with repeated sources by polarizing
and restoring the factorials. The underlying Grassmann integrals
use the same vacuum and the same centered convention. Hence the
coefficient $L_k(f)$ agrees **exactly** with the corresponding
completed connected coefficient for $k\ge3$. This step would
not follow from an older scheme that oversubtracts scalars at
arbitrary orders.

Take the fixed-profile completed limits on the common sequence,
using finite multilinearity for the converging reference vectors
and the finite polynomial for each logarithm coefficient. Apply
(2). This proves (4). The proof uses no differentiation in a
coupling or summation in $k$. Polarization gives the corresponding
connected formula with $2k$ different profiles.

## 4. Recovering the scalar and the scope of the limits

For $F\ne0$, the real cube root of $45\lim L_3(f)$ divided by
$F^2$ gives $\xi$ with the positive mass orientation. When it
is nonzero there is also the test
\[
              \xi=-\frac{56}{17 F^2}\lim \frac{L_4(f)}{L_3(f)} .
\]
These are independent of all the scalar terms in (2) and of
their possibly divergent counterparts at cutoff. They use
sector integrals, with products of integrals representing the
subtractions in the logarithm. They can be compared to the
ordered Ward contact of [the mass reading](contact-limit.md)
without a common choice of vacuum energy counterterm beyond
the original vacuum normalization.

For a scaled physical profile $f_R(x)=f(x/R)$, (2) gives a
second consequence. Let $B_{k,R}$ denote the coefficient of
$t^{2k}$ of $Z_T(t f_R)$ in the limiting theory. For fixed $k$,
\[
 B_{k,R}=\frac{\xi^k R^{8k}F^{2k}}{(2k)!}+O_f(R^{8k-4}) .
\]
Indeed the two local polynomials cost at most $O(R^4)$ each,
and any one occurrence removes at least two powers of $R^4$
from the nonlocal term. For $\xi F^2\ne0$ the limiting ratio
$B_{k,R}/B_{1,R}^k$ is $2^k/(2k)!$. In particular
$2 B_{2,R}/B_{1,R}^2\to1/3$. In the number-free prescription
(1) the ratio holds exactly at every $R$ with nonzero denominator.

This last calculation concerns completed **windows after** the
two regulator limits. It does not identify the full-volume
unsubtracted $R_k$ ratios. In (4) one cannot replace a fixed $f$
by the constant on the moving torus. Nor does (4) prove a
strictly positive lower bound for the sixth-order combination.
These two distinctions matter for the topological distribution
and the normalized first lowering map.
