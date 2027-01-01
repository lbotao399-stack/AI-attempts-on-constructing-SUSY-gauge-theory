# Nonvanishing on the corrected A family by one radial pair

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, adjoint overlap E15.2 and E16.2.
Li Botao, operator. OpenAI Codex GPT-6 /root/magnetic_source, 1 January 2027.
Historical references use input main
[c0acad9ce14bbab6b79b84128e6fcccfd19fa138](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/c0acad9ce14bbab6b79b84128e6fcccfd19fa138).
No change of grade.

**Result.** For the original normalization $\varphi=\mathsf M_+$ of
[Algebra (13)](overlap_supercharge_algebra_dec25.md), the separated constant
of the physical four-space law obeys
$$
 \xi=\omega(\varphi(x)\varphi(y))=\xi_P
 \ \ge\
 \frac{c_{x,f,g}}{C_x\,d^8\int_{[0,1]^4} f\,\int_{[0,1]^4}g}>0
 \qquad(x\ne y).                                                   \tag{1}
$$
Here $x,y$ are separated Euclidean points. The $x$ in the subscripts of the constants denotes the fixed reference
coupling parameter of [Pair (1)–(4)](../mass_gap_20261227/gap_twisted_pair_dec27.md).
The functions $f,g$ and the period $d$ there stay fixed. This is an
implication of the corrected analytic inputs below. The proof uses no
mass threshold, reconstruction on P, pure contact normal form, two-form
descent or nonzero sector expectation. Among the results on the chiral
ring only [Ring, Theorem 1(b)](overlap_chiral_ring_relation_dec27.md)
on **centered** fields is used, in the [corrected proof](corrected_ward_ring_jan01.md).
No conclusion about an absolute sign
of a single bilinear in a vacuum is intended.

We give a replacement for [Nonvanishing §§1–3](../mass_gap_20261227/gap_nonvanishing_dec27.md)
with a smaller comparison problem. Only separated P tests of length at
most three occur after identifying the old fields. One common scalar
estimate and finitely many A detectors suffice for the last step. In
particular neither a rotating family of P tests nor uniform control of
a family of cohomological primitives is required.

## 1. Fixing the physical and auxiliary readings

Use one massless SU(2) adjoint Majorana half-overlap at zero angle with
positive Berezin exponent, fixed orientation, original collar, periodic
links, four antiperiodic spin directions and trivial imposed center in A.
Retain all rank strata and the original signed division. Use the same
[November estimates](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
including §§7–16 and §§118–120 (manuscript blob
**693327be07b624cd7c98344da10f6c6bab533fbb**) and local adjoint hypotheses
of the following inputs.

* Use the [corrected common frame and refit](../actual_C16_analytic_revalidation_20261231/README.md),
  [marked step](../actual_C17_corrected_fixed_order_revalidation_20261231/README.md)
  and [compensated volume bounds](../actual_C18_corrected_normalized_source_20261231/README.md).
  Use the [corrected six-column transport §1](../actual_corrected_high_products_joint_sources_20261231/D05-fixed-six-paired-running-short.md)
  for the charged inverse, with its own newly determined wave and source entries.
* Use [Common (1)–(3)](overlap_schedule_common_dec26.md),
  [fixed-weight Products](../actual_corrected_high_products_joint_sources_20261231/higher-fixed-weight-Products-and-residual.md),
  [field equations §§1,5](../actual_corrected_high_products_joint_sources_20261231/higher-Breaking-FieldEq-reference-and-contacts.md),
  [cluster tuning §§1–2](../actual_corrected_common_gap_original_antecedents_20261231/original-high-Expansion-and-spatial-EnergyNorm.md)
  and [separated symmetry §§1–2](../actual_corrected_common_gap_original_antecedents_20261231/original-all-high-Symmetry-thin-charge-matrix.md)
  on these same A columns. The [corrected expansion](corrected_ward_energy_jan01.md)
  supplies the A side. Section 3 specifies the norm needed **before**
  taking a physical expectation.
* Use the zero-energy-density selection of
  [Vacuum, Theorem 1](overlap_vacuum_energy_zero_dec26.md), with the
  [magnetic comparison](../actual_precone_vacuum_and_first_marked_chronology_20261231/precone-actual-magnetic-vacuum-zero-selection.md)
  and [common-zero correction §§1–4](vacuum_pressure_common_zeros.md).
  Intersect the almost-every-coupling sets and omit the countable union
  of the fixed-period exceptional sets before using any inner limit
  of ratios. The continued ratio is never substituted for an undefined
  cutoff limit at a common zero.

In the fixed-ratio integration choose the support reserves, $L$, then
$h$ as in [Band §5](../mass_gap_20261227/gap_twisted_band_dec27.md) and
Pair §1, and take the reference $x$ sufficiently large for one fixed
pair of nonnegative smooth profiles positive on open sets in two
disjoint balls. Take $d$ the least power of three with
$n=n_0 d\ge x^{1/4}S_x^{-3/8}$, $S_x=\exp((\log\log x)^2)$.
Discard the initial A periods smaller than $d$. On P take periodic spin
and just the magnetic plane 12. This P for each A cutoff uses the
**current larger A box's** bare parameters, spacing, inverses and scalar
per site. The increasing integration in Common (1) starts from that
identical bare end. P in this test is distinct in purpose from the
period-by-period pressure comparison used to select $e=0$.

In particular for the charged matrices of [Witness (15)](overlap_running_witness_dec25.md),
at finite depth $N$ the insertion at the reference end is $\mathsf G_N v_+$.
The calculation in the corrected frame is
$$
 \begin{aligned}
 C_{N,0}\mathsf G_N v_+
 &=\frac{L^{3N}}{\prod_{j<N}\lambda_j}
   M_{N-1}^{-1}\cdots M_0^{-1}M_0\cdots M_{N-1}v_+\\
 &=\frac{L^{3N}}{\prod_{j<N}\lambda_j}v_+ .
 \end{aligned}                                                     \tag{2}
$$
Only the charged block occurs. Its positive eigenvalues follow from
the real symmetric signed form and the corrected
$\|L^3M_j-1\|\le1/4$. The eigenvalues of
$L^3M_j$ are its common diagonal entry plus or minus its off-diagonal
entry. Since $\lambda_j\ge3/4$, the ratio of the other eigenvalue
to $\lambda_j$ differs from one by at most
$(8/3)|\operatorname{off}(L^3M_j)|$. The seeded off-diagonal bound
$C e^{-cS_{x_j}^2}$ is summable with tail at most $C_B x_q^{-B}$
above $q$ for every fixed $B$, since $x_j$ increases by a fixed
positive increment and $S_y^2/\log y\to\infty$. The product error
is at most the exponential of the sum of these bounds minus one.
First pass a **fixed prefix** through the ordered limits. The uniform
tail identifies the limit of (2)'s reference vectors with
$\mathsf G_\infty v_+$, including when the entries depend on the A
box. A fixed pure reference coordinate in place of $\mathsf G_N v_+$
would not establish the sign of the finite pair.

## 2. Why the fixed positive bound survives the frame correction

Use [magnetic lifts §§1–4](../actual_corrected_common_gap_original_antecedents_20261231/magnetic-complete-lift-negative-tests-and-frames.md)
and [the corrected Pair and Band comparison §§1–3](../actual_corrected_common_gap_original_antecedents_20261231/magnetic-Pair-Band-Functional-Nonvanishing.md).
Here are the two distinct uses of that comparison.

1. In the transport to the terminal scale, lift the complete read
   including failed decisions, guards, relative frame paths and every
   shared tag. In the same lift with site changes $h_x$, couple the
   Haar frames by $g_P(x)=g_A(x)h_x^{-1}$. The arguments to the Borel
   choices then agree exactly. The two reference projections are still
   distinguished, and the relative rotation and its Fock action
   conjugate at their endpoints. The central commutator of the two
   magnetic transitions disappears on the adjoint. A winding read
   retains its actual transport and is charged as a long list.
   For $T_s=nL^s/b_s$, $T_{s+1}\ge (L/2)T_s$, the logarithm of the
   product of fixed-step losses $C x_i^C$ from $s$ to $j$ is at most
   $(c/8)\sum_{i=s}^j T_i\le cT_j/4$ after delay. This gives Pair (5)
   for one marked root and its scalar before summing roots. A joint
   cluster with the two separated marks requires cover at least
   $c_{f,g} T_s$. Its volume factor $(nL^s)^4$ is paid once at
   emission. The total joint error is bounded by
   $C a_0^8 n^4 e^{-c'_{f,g}n/b_0}$ as in Pair (6).
2. On the terminal patch, $n^{-2}/t\le S_x^{-1/4}$ and
   $n^4w(x)\le81S_x^{-1/2}$ by Pair (7). All tested plaquettes on
   this patch are good even after the fixed powers of $b_0$ in
   the radial charts. The terminal relative rotation is identity.
   This is a statement on these terminal arguments only. Earlier
   changes were accounted for in step 1. Use [Stationary §§1–3](overlap_occupied_stationary_dec24.md)
   with the regenerated coefficients. Each graph term has a
   curvature factor of size $C n^{-2}$ or an actual full-period
   label costing $C_L e^{-c_L n}$. Thus for the occupied projection
   $H$ and graph $C_0$ of Band the Gram inverse
   $(1+C_0^*C_0)^{-1}$ on the occupied space gives
   $\|F-H\|\le C_L n^{-2}$ in the absolute row and column bound.

For clarity, the only singular-value comparison needed is the finite
terminal one of Band §§1–4. The clutched smooth test there has four
plus zero sections and no minus section by the index and the
opposite-duality estimate. With $D_F=P_+F+P_-(1-F)$, (3)–(4) of Band
give four independent plus trials of size $C_L/n^2$. A sequence of
five orthonormal trials with $n\|D_F u\|_2\to0$ would have orthonormal
continuum kernel limits by compactness of the piecewise interpolants
and the adjoint sampling estimate. A minus trial with this property
is excluded in the same way. Hence the fifth and minus minima are
at least $c/n$. A value $0<c'<1$ in the plus singular block would
have a matching minus value, since for $P_+FP_+u=(c')^2u$,
$\|P_-Fu\|^2=(c')^2(1-(c')^2)\|u\|^2$ and
$P_-(1-F)P_-Fu=(c')^2P_-Fu$. Thus all four small plus values are zero.
This tests a fixed magnetic gauge patch and says nothing about the
energy spectrum of the physical theory.

Band (6)–(10) now apply to the actual corrected stationary graph. The
determinant $A(U)$ of the plus projection on the occupied frame
is at least $(c/n)^{6n^4-4}$. Every error after dividing by this
determinant **once** carries the four missing creations, each bounded
by $C_L n^{-2}$. The two root counts $n^8$ therefore cancel against
$n^{-8}$. With the original $h>2+2C_*$ the norm controls also the
higher-slot tail. The projected frame has sampled $\ell^2$ error
$C_L/n$ and site bound $C_L n^{-2}$. One displaced-slot replacement
therefore costs at most
$$
 C_L(1+b_0)^4 (n^2/n)\,n^{-6}\,n^4
       = C_L(1+b_0)^4/n .
$$
The derivative cost of the short-coefficient replacement is at most
$C_{L,h}(1+b_0)^2 n^{-2}/t$, tending to zero. The constant reading
$P_3 U_0^o v_+=v_+$ uses the corrected A inverse. This is the
two-slot calculation of Pair (8)–(9), including $a_0^8 h^{-4}$.

At fixed microscopic links the undivided pair is supported on the
pure four-plus stratum by the ordered exterior expansion of
[Separation (1)](chiral_bilinear_separation_law.md). For a paired
isometry $E$ its polarization is
$$
 \tau\big(((\tau H_f)1-H_f)H_g\big),\qquad H_f=E^* f E,\quad
                     \tau B=\tfrac12\operatorname{Tr}_{\mathbb C}B .
$$
The two eigenvalues of $H_f$ on quaternionic lines exchange places
in $(\tau H_f)1-H_f$. The expression is nonnegative even for
noncommuting compressions, by inserting $H_g^{1/2}$ on both sides
under the trace. The two signs of the plus insertion cancel, and
the congruence from $JH_f$ to $H_fJ$ in Pair §4 has determinant one.
The same polarization for the continuum frames is at least
$2\lambda_f\lambda_g>0$ by unique continuation as in Pair §4.
Choose $x$ so the total terminal error in those units is at most
$\lambda_f\lambda_g$. The positive microscopic marginal after the
empty auxiliary reading permits keeping just the terminal chart in
the integral. Thus the compensated numerator is bounded below by Pair (10),
$$
 c_{x,f,g}=e^{-C(1+x)n^4}(c n^{-12})^{4n^4}
             (c/n)^{6n^4-4}a_0^8h^{-4}\lambda_f\lambda_g>0 .
$$
Separately the flat magnetic chart of Pair §3 gives a positive
compensated vacuum lower bound and the absolute estimate gives its
upper bound $C_x$. The two charts need not coincide. No division
by a vanishing conditional vacuum was performed.

## 3. Carrying the scalar through the comparison

Use [Functional §§1–5](../mass_gap_20261227/gap_periodic_functional_dec27.md)
with the [corrected whole-input telescope §§1–4](../actual_corrected_common_gap_original_antecedents_20261231/whole-canceled-AP-high-marked-source.md).
For the two integrations subtract the logarithms of the compensated
**A** integrals, which have the identical original denominator.
Multiplying by the P/A physical volume ratio gives
$$
 |u_0^{P,1}-u_0^{P,2}|
 \le C((d/a_0^1)^4+(d/a_0^2)^4).
$$
This fixed constant transfers the P vacuum bounds to the second
integration. The normalized lower bound $c_{x,f,g}/C_x$ uses the
first integration where both compensators cancel exactly.

In the increasing schedule write $M_{s,t}=a_s/a_t$ and now
$u_s=(d/(a_s b_s))^{3/4}$ for the comparison rate of Functional (2).
Use its one-step loss $B_s$ before moment cancellation. The elementary
telescoping here is important. For the two linear marked maps, apply
the P map to the difference of the prepared arrays and the difference
of the maps to the complete A array. At the rooted scalar output use
the same identity before emitting the scalar. The hard decisions
are coupled on the full short roster of §2, and a distinguished changed
occurrence or a long path costs the spare exponential. For A bound
$K_s$ with $K_{s+1}\le B_s K_s$, Functional (3)–(4) thus give
$$
 D_s\le B_s(D_{s+1}+e^{-c u_s}K_{s+1}),\qquad
 D_s\le C K_s\sum_{t\ge s} e^{-c u_t}\prod_{i=s}^t(1+B_i)^2
          \le C'K_s e^{-c'u_s}.                                  \tag{3}
$$
Here $D_s$ includes the actual birth tail. Indeed
$\sum_{i=s}^t u_i\le3u_t/2$ and $\log(1+B_i)/u_i\to0$.
For fixed $p,\delta>0$ the small row bound
$K_s=C M_{0,s}^p M_{s,N}^{-\delta}$ therefore keeps the factor
$M_{0,N}^{-\delta}$ after **all** emitted differences are added, since
$M_{s,N}^{-\delta}=M_{0,N}^{-\delta} M_{0,s}^{\delta}$ and
$\sum_s M_{0,s}^{p+\delta+4} e^{-c'u_s}<\infty$.
For separated products each partition uses the small label exactly
once. A mixed birth has the extra cover cost
$\exp(-c M_{0,s}^{19/20})$ before its scalar support is erased.
This is Functional (5) on the enlarged reads.

For an A null vector use the actual approximants in
[Field equations (12)–(15)](overlap_schedule_field_equations_dec26.md).
Both on A and on P the raw row with **A centering** has the form
$$
 R^{V_N}-(G^{V_N}-\omega_{\rm A}(G^{V_N})).
$$
The second part vanishes by (3) with $\delta=1/20$ and the A
centering after the common scalar extraction. For the first, integrate
the actual P gauge and Berezin derivatives on the undivided rows.
Use the differentiated weight on a failed plaquette. The remaining
hit on a separated label has a disjoint stencil or a path bound
$C a_N^{-C}e^{-c/a_N}$. The fixed-ratio whole-line estimate of
Functional §4 uses at most $m-1$ joins for $m$ marks. The factor
$C_m^{N+1}(1+N)^m$ in that fixed-ratio depth and the finite powers
at the joins are bounded by a power of $a_N^{-1}$, absorbed by
the path bound. This works also with empty spectator. It gives
the A quotient **including the scalar** in P. Applying the same
argument to [Older fields (9), Theorem 2](overlap_schedule_older_fields_dec26.md)
identifies the two fields of (2) in P as $\varphi$. Hence
$$
 \omega_P(\varphi(f(\cdot/d))\varphi(g(\cdot/d)))\ge c_{x,f,g}/C_x. \tag{4}
$$

For the two-field expansion at $r=a_l$ on interior levels, use
[Expansion (8)–(16)](overlap_schedule_expansion_dec27.md).
The $l$ here is the merging level. Above it (3) bounds changes
of the inputs, the connected term and the scalar differences.
At the merge retain the actual disjoint exceptional supports.
The core with cover $k$ has at most $C(1+b_l)^4k$ sites and
the hit sum is bounded by this count times
$C(e^{-c'_j S_l^2}+e^{-c u_l})$. Its exponential is at most
$e^{k/8}$ after delay. One distinguished hit in the difference
costs only an additional linear factor in $k$ paid by the spare
cover. At and below $l$, (3) must be applied to the **entire tuned
remainder** with
$$
 K_s=\Xi_l^C M_{s,l}^{-\theta},\qquad
 \Xi_l=\exp((1+\log\log x_l)^7),\qquad
 \theta=\varpi+1-1/100.
$$
This is the required A input from the marked expansion. Bounds on
the two singletons separately would lose the indicated power.
The scalar differences below the merge are at most
$$
 C\Xi_l^C M_{0,l}^{-\theta}
     \sum_{s<l} M_{0,s+1}^{\theta+4} B_s^2 e^{-c'u_s}.
$$
The sum is bounded independently of $l$. At a first connection to
a fixed spectator use $M_{s+1,l}^{-\theta}$ with the mixed cover
cost above. This absorbs the subsequent loss
$\exp(C(1+\log M_{0,s+1})^2)$ summably at large $s$. At bounded
$s$ the missing factor $M_{0,s+1}^\theta$ is bounded. The same
argument at $l$ applies when any proper subset already met the
spectator before merging. The uncentered comparison therefore
works with the A number. Explicitly, for the uncentered cluster $X$, the uncentered
comparison field $Y$ and the A scalar $N$ at the merge, the recentering
identity is
$$
 \nu(XW)-\omega(X)\nu(W)-\nu((Y-\omega(Y))W)
 =\nu((X-Y-N)W)-\omega(X-Y-N)\nu(W).
$$
The second term uses only the A empty-word remainder. For separate
centering of the two inputs expand the product and use the same
identity on its two singletons with the same A means, as in Functional
§5. Substituting a P-centered $Y$ would drop $m_P(D_r)$ below.

For two fixed smooth shapes of disjoint supports, total weight
$\bar\sigma$ and the allowed order $\varpi$, write $A_r(z)$ for the
pair and $\psi^{r,z}=r^{-4}\psi((\cdot-z)/r)$ for the radial
unit-integral comparison test. In reference units the total loss
$3/200+1/100+1/100=7/200<1/10$ includes the centering allowance,
the conversion and $\Xi_l^C$. For both $\nu=\omega,\omega_P$ this gives
one common $D_r\in\mathcal Q_\varpi$ with
$$
 \left|\nu(A_r(z)W)-\omega(A_r(z))\nu(W)-
       \nu(\overline O(D_r;\psi^{r,z})W)\right|
       \le C_W r^{\varpi+1-\bar\sigma-1/10}.                      \tag{5}
$$

All subselections here can be made on the already selected A limits.
First take cutoffs at each fixed A period, then that period's sequence
to infinity. At both stages the fixed-level bounds of Functional §3
give a diagonal subsequence on countable dense tests in separated
rational boxes. Finite derivative bounds extend the result and give
translation covariance by the common microscopic mesh, with the
adjoint seam change on P. For any fixed $l$, the coefficients can
be selected on the same subsequence as the limits by the finite
thin bounds. There are only countably many $l$ and finitely many
shapes needed below. Translation moves the center without changing
the coefficient. In particular $l\to\infty$ is **last**. No
subselection can change (4) or the previously fixed A law.

## 4. Transferring only the needed fluxes

Use [Symmetry (1)–(5)](overlap_schedule_symmetry_dec26.md) at $e=0$.
Let $J_\mu$ in this paragraph denote a component of the **dotted**
current and $\mathsf Q$ its variation. Its divergence is A-null at
weight $9/2$, hence also vanishes beside separated labels in P by
§3. Patch by a partition of unity off the other supports, using
periodic spin on P. For $V\in\mathcal Q_w$ take the inner profile
in the shell calculation to be precisely $\psi$. This fixes the smearing
on the two sides of (6) before estimating their difference. Choose $F_0=1$
near its support and compactly supported. For $F_{r,z}=F_0((\cdot-z)/r)$,
$$
 J_\mu(\partial_\mu F_{r,z})=
       r^3 J_\mu((\partial_\mu F_0)^{r,z}).
$$
Use (5) for the current and $V$ with $\varpi=w+1/2$. The A number
vanishes by the separated Ward identity with empty exterior, and
$3+w+1/2+1-7/2-w-1/10=9/10$. Absorb $r^3$ in the coefficient,
again denoted $D_r$. Smear $z$ against $g$ and replace the shell
by one fixed $\partial F$ enclosing $\operatorname{supp}g$.
The difference of the cutoffs is supported away from the inner
insertion and spectators. The A identity now gives
$$
 \left|\omega\big(\overline O(D_r-\mathsf QV;g*\psi^{r,0})W\big)\right|
       \le C_{g,W}r^{9/10}.                                        \tag{6}
$$
There is no error from two different approximate identities.
At each needed weight choose finitely many $(g_i,W_i)$ whose
evaluations separate the quotient, by its definition and finite
dimension. A square separating minor converges as $r\to0$ to its
invertible unsmoothed value. The inverse norms are bounded, so
$\|D_r-\mathsf QV\|\le C r^{9/10}$. This also holds for a basis
of inputs at once. The separated P bounds in (5) then give
$$
 \omega_P(J_\mu(\partial_\mu F)\overline O(V;g)W)
     =\omega_P(\overline O(\mathsf Q V;g)W).                        \tag{7}
$$

For $W=1$, use $1-F$ on P. Its derivative is the negative of the
enclosing derivative and it vanishes near the insertion. Thus the
translation-invariant mean per unit volume $m_P$ of the A-centered
field obeys $m_P(\mathsf Q V)=0$. For two fields use one minus the
sum of two disjoint enclosing cutoffs. Moving the odd current to
the second slot gives $(-1)^{|V_1|}$. Only $w\le11/2$ is needed
for the single-insertion assertion. For two insertions the inputs
have weights $3,7/2$.

In fact take $V_1=\mathsf Q_\beta\varphi$ with **undotted** charge
$\mathsf Q_\beta$, and $V_2=\varphi$. By Algebra (13),
$\bar{\mathsf Q}_{\dot\beta}\varphi=0$ for either dotted component.
In both functionals the resulting identity on disjoint tests is
$$
 \begin{aligned}
 0&=\nu((\bar{\mathsf Q}_{\dot\beta}\mathsf Q_\beta\varphi)(f_1)
                      \varphi(f_2))
  -\nu((\mathsf Q_\beta\varphi)(f_1)
                      (\bar{\mathsf Q}_{\dot\beta}\varphi)(f_2))\\
  &=\mathfrak c\,\nu((\partial_{\beta\dot\beta}\varphi)(f_1)
                       \varphi(f_2))
   =-\mathfrak c\,\nu(\varphi(\partial_{\beta\dot\beta}f_1)
                       \varphi(f_2)).
 \end{aligned}
$$
Here $\mathfrak c>0$ is the coefficient of the mixed bracket.
Its four spin components span all four derivatives. Exchange the
two even insertions to get the other four derivatives. The complement
of the diagonal is connected in both cases, so the two distributions
are constant there. Denote the constants by $\xi,\xi_P$. In (4)
each profile integral contributes $d^4$, giving the lower bound in
(1) for $\xi_P$. This argument does not use the axial descendant
normalization to prove constancy.

## 5. One finite obstruction estimate

Take two smooth radial profiles of integral one supported, respectively,
in a ball and a concentric annulus at positive distance from the ball.
These are admissible disjoint shapes for (5), distinct from the two
macroscopic tests of (4). For their pair of $\varphi$ insertions,
$\bar\sigma=\varpi=6$. The empty P exterior gives
$$
 |\xi_P-\xi-m_P(D_r)|\le C_P r^{9/10}.                             \tag{8}
$$
In A the pair and $\psi$ are invariant about the common center under
proper rotations, and the pair has charge zero modulo four. Let $U$
act on $\mathcal Q_6$ by a fixed such rotation or charge. Apply
the A bound to the inverse-transformed exterior and transport the
test back by covariance. Equivalently rotate the center and its
smearing as well. The resulting bound has $UD_r$ in place of $D_r$
for the very same pair. Subtract and use the fixed detectors of (6)
at weight six. Thus $\|(U-1)D_r\|\le C_U r^{9/10}$.
Choose finitely many $U_i$ with common fixed space precisely the
neutral Spin(4) scalars. As long as the intersection is too large,
one further group element moves a vector in it and drops its dimension.

Set $q=\bar{\mathsf Q}_-$. In A the radial pair is $q$-closed.
Apply (5) to the signed sum $qW$ of variations of a fixed separated
word. Both $\omega(A_r(z)qW)$ and $\omega(qW)$ vanish. As $D_r$
is even, the Ward identity gives
$\omega(\overline O(qD_r;\psi^{r,z})W)
=-\omega(\overline O(D_r;\psi^{r,z})qW)$. With the fixed detectors
at weight $13/2$ this proves $\|qD_r\|\le C r^{9/10}$.
No derivative has been put on a shrinking profile.

On the centered space $\mathcal Q_6$ we have the finite inequality
$$
 |m_P(V)|\le C\left(\|qV\|+\sum_i\|(U_i-1)V\|\right).               \tag{9}
$$
Indeed the kernel of the map on the right is a subspace of sector
$(0;0;0)$ of Ring, Theorem 1(b). Every vector in the kernel has
the form $qY$ with $Y\in\mathcal Q_{11/2}$. Its P mean is zero by
(7). On a fixed complementary space the map is injective, with
bounded inverse on its finite-dimensional image. This proves (9)
even when $m_P$ itself is not invariant under the rotations. Keeping
the identity in this space would make (9) false since $m_P(1)=1$.

Finally (8)–(9) give $|\xi_P-\xi|\le C' r^{9/10}$ on the same
interior levels. Sending $r$ to zero proves (1). The lower bound
can depend on $x,d$ and the fixed tests. No large-$x$ or large-$d$
limit of that bound was used.

The surviving analytic hypotheses are the original local
integration, stationary, transport and high-source estimates listed
in §§1–3 and the indicated separated cohomology statement. The
comparison only requires the smooth tuned A expansion in (5).
The graph-norm expansion needed later in descent is a separate issue.
The [finite check](check_corrected_ward_nonvanishing.py) tests the
source order, signs, degree arithmetic and finite obstruction method.

Signed by OpenAI Codex GPT-6 under Li Botao.
