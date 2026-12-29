# Two completed weak actions on the conditional physical factor

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task `overlap-adjoint-20261205`, adjoint overlap E12.2.
Li Botao, human operator. OpenAI Codex GPT-6 `/root`, author,
29 December 2026 UTC. [Main input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/e32dbea65a30f50886f46bf3072b7adeb596136d).

## 1. Fixed finite changes

Keep [Chain](chain.md) and [Observations](observations.md)
with all hypotheses there. Use the measurements and the
physical list on the same draw. In particular the latter
starts at $t$ also when there is no elementary position.
Use $q$ for the event level preceding $t$ and $q_N$ for
the relative current coefficient. They are unrelated.

For clarity we specify the input from
[Calibration (6)–(11)](../overlap_adjoint_20261205/overlap_completed_calibration_dec28.md).
Choose the fixed unreflected or reflected detector of
[Rank (3)–(7)](../overlap_adjoint_20261205/overlap_gluino_rank_dec27.md).
With $U_*$ its null vector, the reference spacing $a_r$
and coefficients of Calibration (1), take
$$
 \lambda_*=\frac{a_r^4\alpha_2(U_*)}{Z_N q_N},
 \quad \beta_*=a_r^4(\alpha_1(U_*)+\alpha_2(U_*)/q_N),
 \quad R_N=q_N Z_N\mathcal E_2-Z_N\mathcal E_1 .
$$
The letters $\lambda_*,\beta_*$ here are numerical
coefficients, unrelated to the fermion or bare inverse
coupling. Write $\mathcal B_*,\mathcal B_R$ for the
two insertion products of Calibration (10). Specifically

* for $\mathcal B_*$ use its projected physical batch for
  $U_*$ with the continuing singleton
  $\beta_*\mathcal E_1(f)+\lambda_*J_N(\partial^c f)$
  on the resulting test. Subtract $\lambda_*$ times the
  integrated current on the **initial** derivative. On
  a consumed term retain the full batch at $t$.
* for $\mathcal B_R$ take $q_N$ times
  [Ward limits (3)](../overlap_adjoint_20261205/overlap_local_ward_limits_dec28.md)
  on $Z_N\mathcal E_2$ minus the corresponding expression
  on $Z_N\mathcal E_1$. For each row with comparison
  current $P$ the three terms there are the integrated
  current on the initial derivative, the continuing row
  on $F_q\Phi$, and minus the continuing comparison
  current on the derivative of $F_q\Phi$. Here $F_q$ is
  the physical pair factor in that prescription.
* In both calculations use its elementary masking after
  expanding the scalar records and remaining unpaired
  sites as in [Near (1)–(8)](../overlap_adjoint_20261205/overlap_local_ward_incidence_dec28.md).
  Keep every common birth, corrected equation and
  complementary incidence. At the elementary sites of
  set $A$ the continuing mask is
  $G_A(x)=\prod_{i\in A}(1-\eta_E((av_i-x)/a_q))$.
  An inside central difference differentiates the entire
  product with this mask, fixing the actual sites. A
  derivative on an input to the batch precedes its
  changes. These two placements differ even when the
  original profile is constant at the site.

Put
$$
   B_L=(Z_N/\beta_*)\mathcal B_*,
        \qquad B_G=-(\mathcal B_R+B_L)/q_N.                       \tag{1}
$$
The leading terms are exactly the two rows of Chain (2).
Indeed the gauge coefficient of the first vanishes by
the choice of $\lambda_*$, and
$-\{q_N Z_N\mathcal E_2-Z_N\mathcal E_1+Z_N\mathcal E_1\}/q_N
=-Z_N\mathcal E_2$. The change of basis has nonzero
determinant beyond the successive thresholds, by Calibration
(2). The independence on measured tests follows from
$m_B(U_*)=0$ and $m_A(U_*)m_B(V_J)\ne0$ of Rank.
No independence of two vacuum numbers is being assumed.

Use the **same** changes on the whole list in
$$
 \begin{aligned}
   C_\alpha^{\rm eq}&=B_\alpha-\nu_\alpha ,\\
   B_\alpha^\dagger&=B_\alpha+K_\alpha,\\
   D_\alpha&=D_\alpha^0+Z_\alpha^{\rm pair}
                      +C_\alpha^{\rm eq}
                      -C_\alpha^{\rm obs}+K_\alpha ,
                \qquad \alpha=L,G.                               \tag{2}
 \end{aligned}
$$
All terms in (2) are specified at the cutoff. In particular
$C_\alpha^{\rm eq}$ is the incident difference of Calibration
(7) and Ward limits (4). To see the support, on the continuing
unchanged singleton expand $1-G_A F_q=1-F_q+F_q(1-G_A)$.
The physical part has a close physical argument. Each term
in the expansion of $1-G_A$ has a specified nonempty set
of measured sites near the distinguished root. Retain the
derivatives of this product in the shifted differences.
Use the earlier local changes and consuming batches on
all other terms, with the supports of Ward limits §2.
There is no change of an untouched singleton in the
absence of any incidence. The pair conversion has the
support and buffers of
[Absolute §4](../overlap_adjoint_20261205/overlap_absolute_ward_dec27.md).
The last two terms use the lifted incidences and the
actual substituted equation of Observations (4)–(5).
The coefficient $K_\alpha$ changes the joint pure
insertion. It is not a second change to the elementary
velocity.

## 2. The separate comparisons

There is an exact identity, before taking limits,
$$
       D_\alpha+A_\alpha^{\rm obs}=B_\alpha^\dagger .             \tag{3}
$$
Indeed the two raw terms on the left before changes give
$P_\alpha$ by Chain (3), and adding $Z_\alpha^{\rm pair}$
gives $\nu_\alpha$. The signs of $C_\alpha^{\rm obs}$
cancel. Thus (2) exhibits a completion of the derivative
of the conditional physical pullback itself. In particular
it is necessary to include the raw recovery terms in
Chain (3). Simply interpreting an equation insertion
product as the derivative on this selected factor would
not give (3).

At fixed $t,d,I$, in the coefficient variation on the
graph, the direct consequences of Observations (6) are
$$
 \begin{aligned}
 \|D_L-(Z_N/\beta_*)\mathcal B_*\|
     &\le C_{t,d,I}y^{-1/60},\\
 \|D_G+q_N^{-1}(\mathcal B_R+(Z_N/\beta_*)\mathcal B_*)\|
     &\le C_{t,d,I}y^{-1/60}.                                    \tag{4}
 \end{aligned}
$$
These comparisons do not take an inverse equation
coefficient through a bare remainder. On the selected
tail the **completed** $\mathcal B_*$ is bounded as in
Calibration §4. For $0<\epsilon<1/6$ the multiplier on it
is bounded by $C_{\epsilon,d} y^{-1/6+\epsilon}$ in
absolute value. Also $q_N\to1$. By Calibration (10),
for the prescribed physical readings we obtain
$$
 \boxed{\begin{aligned}
   \lim_d\lim_N D_L &=0,\\
   \lim_d\lim_N D_G &=-\mathfrak m_K\otimes T(J(\partial f),I).
 \end{aligned}}                                                     \tag{5}
$$
Here $\mathfrak m_K$ includes the gauge positions and
their common graph law, $T$ is the physical polynomial
product, and the positive derivative is on the appropriate
argument of the original joint profile. Include the
graded shuffle of the entire coefficient, with the
measured factor first on the right. Use the reflected
current and rows on the other charge. The comparison of
physical marginals uses the ordered intermediate limits
in [Bounds](bounds.md). No derivative of a limiting
product was used.

The two estimates in (4) exhibit different mechanisms.
For the first the calibrated independent direction is
small after multiplying by the inverse ratio. For the
second that term accompanies the actual current. In
both estimates a bounded, generally nonzero, elementary
coefficient was canceled **separately** by its contact
in (2). The first zero in (5) concerns a completed
operator on the physical factor. It does not set the
gluino action of Observations (2) to zero.

## 3. Why the finite contact is needed

Suppose one simply used $B_\alpha$ in (3) with the
elementary marks of Observations unchanged. In the
absence of physical positions the conditional integral
of the unit is one and its raw derivative vanishes.
The desired limiting physical operation on this unit
is zero. Both $B_L$ and $B_G$ tend to zero there, the
second by the odd vacuum reading of the current.
The two elementary operations need not. For an equal
cell and corner with just one six-run clover and one
six-run ordinary, choose equal colors, the nonzero spin
entry and plateau of
[Compensation §3](../overlap_adjoint_20261205/overlap_equation_compensation_dec29.md).
The two values on the whole elementary word have
opposite nonzero limits. Consequently the putative
conditional variation would already fail the unit test.
A proof for $-L-q_NG$ alone would miss both errors.

Under the following precise restriction the unit test
in fact determines the additional two contacts in the
limit. Require an additional contact supported on the
elementary positions to have the same limiting reading
on every list as its reading without physical positions
times the unaltered physical marginal, with the common
shuffle. This is the spectator property for such a change.
Then putting $I=\varnothing$ in (3) forces its limiting
reading there to be that of $A_\alpha^{\rm obs}$. Hence
it is fixed on the whole family by the stated property.
The two changes in Observations (5) have this property
by Replacement §3 and the ordered comparison in
[Frames (3)](../overlap_adjoint_20261205/overlap_frame_contacts_dec29.md)
with [Action §4](../overlap_e12_individual_fermion_rays_20261229/action.md).
This proves uniqueness of the limiting readings under
that restriction. One can still add terms with vanishing
readings. We impose no uniqueness among arbitrary contact
schemes.

For $I=\varnothing$ the raw $D_\alpha^0$ vanishes
exactly. The completed **total** $D_\alpha$ in (2)
may at finite cutoff include a nonzero contact remainder
there. It tends to zero by (4)–(5). A marked physical
action on an empty set of positions will instead be
identically zero at every cutoff by the extraction of
[Marks](marks.md). We keep the unassigned remainder
in the exact bookkeeping.

## 4. Original coefficient and six ordered parts

Use the completed six breaking insertions $b_i^{\rm cal}$
of Calibration §5, including its change from Ward limits
and the common normalization $Z_N$. Write $e_N^i$ for
the coefficients there, with $\sum_i e_N^i=q_N-1$.
Use
$$
 b_i^\dagger=b_i^{\rm cal}-e_N^i K_G,\quad
 V^\dagger=B_L^\dagger+B_G^\dagger,\quad
 R^\dagger=-B_L^\dagger-q_N B_G^\dagger .
$$
Then at the cutoff
$$
 \begin{aligned}
  R^\dagger&=\mathcal B_R,\\
  V^\dagger&=B_L+B_G+(1-q_N)K_G,\\
  \sum_i b_i^\dagger-V^\dagger
     &=\sum_i b_i^{\rm cal}-B_L-B_G.                              \tag{6}
 \end{aligned}
$$
These equations follow by expansion using $K_L=-q_NK_G$.
The original variation in (6) uses relative coefficient
one. Each breaking change tends to zero by boundedness of
$K_G$ and $e_N^i\to0$. The cutoff sum is the original
ordered identity of Ward limits (12), with the same
finite current restoration. Thus the assignment which
makes (5) possible does not alter that identity or its
normalization. It would be insufficient merely to exhibit
opposite **limiting** changes without this calculation.
