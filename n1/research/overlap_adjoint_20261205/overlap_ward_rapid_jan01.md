# Simultaneous Ward normalization by an enclosing stress test

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, E15.2 and E16.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 1 January 2027.
Input [2900fd852f4445a31e641096b644335fddb4e283](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/tree/2900fd852f4445a31e641096b644335fddb4e283).
Base main **0006202d28a0c0c761ed208fb1d4df7d36ce2843** contains that input.
All file and equation references below are to this input unless indicated.
For the current proof, [Corrected construction §§1–8](overlap_joint_construction_jan01.md)
supersedes the indicated passages, including every use of the marked short-distance
estimates, the A/P comparison and the boost in Curl locality (6).
Use the [support identity](overlap_anchor_flags_jan01.md) before tuning.
This is a replacement proof for the construction, with no change of grade.

**Claim and scope.** Under the pre-normalization inputs below, the conclusions
of [Lift](overlap_gap_ward_lift_dec27.md) hold with a single choice of
local numbers for stress and both chiralities, at once on every finite list,
with the original singleton centering. Use that choice throughout the
[ordered measured hierarchy](overlap_joint_currents_ordered_dec28.md).
Neither a common threshold nor a positive threshold in individual sectors
is a hypothesis or a step of the proof. We need no decay rate for the
operator norm of the heat semigroup on the vacuum complement.

The estimate needed for this route is integrability to arbitrary
polynomial order **including the spectator diagonals**. Sections 1–3 deduce
it separately in almost every vacuum. Section 4 passes through finite linear
relations, without integrating any higher jet over the vacuum decomposition.
The choice need not agree with a previously selected finite counterterm.
In particular (15) below replaces the mean formula in Lift (3).
Only the same allowed equation and numerical changes are used.

Keep the massless fitted SU(2) adjoint Majorana half-overlap with positive
exponent, fixed orientation and smooth collar, periodic links, spin AP in
four directions, zero angle and trivial imposed center. Keep every
saturation and the one original signed vacuum division, cutoff limit at
fixed selected period first, then selected periods, the same almost-every
coupling qualification and the zero-energy-density selection. Retain the
adjoint extensions of the [November inputs](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02)
including Proposition 118.6 and Lemmas 118.7 and 125.5, pp. 954–955 and
1020–1022, manuscript blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Every physical input must hold on that same family.

## 1. Where the infrared input enters

Use the **original completed products with their numerical contacts**.
The required inputs and the precise stopping points in the earlier arguments
are as follows.

* [Fibers (3)–(6)](overlap_diagonal_density_fibers_dec26.md),
  [Tempered (1)–(4)](overlap_diagonal_density_tempered_dec26.md) and
  [Sector identities §1](overlap_diagonal_density_charges_dec26.md)
  give sector slab products, their bounds on translated tests, the
  rotation law and the original local identities. Use
  [Flux (2)](overlap_full_action_flux_dec26.md) and
  [Ward (1)–(3)](overlap_full_action_ward_dec26.md), in particular the
  translation plateau on a whole completed product. Use
  [Sectors, Theorem 3](overlap_schedule_sectors_dec26.md),
  [Operators (5)–(9)](overlap_schedule_operators_dec26.md) and
  [Expansion operators (5), (6), (20)](overlap_schedule_expansion_operators_dec27.md)
  for the simple vacuum, positive cone, polynomial energy bounds and
  local action of the supercharges. The sharp-time bound uses Operators (24).
  These uses precede removal of numbers.
  As in Fibers, work on one full-measure set by intersecting for
  countable dense tests, labels and strict rational margins, then
  extending by the stated bounds. Only finitely many rotations per
  arity will be needed.
* For the soft estimate use [Descent (1)–(9)](../mass_gap_20261227/gap_separated_descent_dec27.md),
  [Curl locality (1), (9)](../mass_gap_20261227/gap_curl_locality_dec27.md)
  and [Sector (3)–(7)](../mass_gap_20261227/gap_sector_dec27.md).
  This includes the short-distance expansion in the spatial energy norm,
  [Ring, Theorems 1–2](overlap_chiral_ring_relation_dec27.md),
  the [curl identity](overlap_curl_identity_dec27.md) and the **separated**
  supersymmetry identities. The nonzero separated chiral pair is material.
  At the scope of [Pair](../mass_gap_20261227/gap_twisted_pair_dec27.md),
  [Band](../mass_gap_20261227/gap_twisted_band_dec27.md) and
  [Functional (7)–(9)](../mass_gap_20261227/gap_periodic_functional_dec27.md),
  [Nonvanishing §§1–3](../mass_gap_20261227/gap_nonvanishing_dec27.md)
  gives it before any spectral conclusion. In its notation the auxiliary
  periodic single-flux comparison uses the physical A normalization.
  Use [the smooth vacuum compression argument](overlap_vacuum_chiral_square_jan01.md)
  for constancy and for the square after Descent (5). It gives
  $$
   |\xi_P-\xi|+\|(z_\varphi^2-\xi)\Omega\|\le C r^{9/10}
  $$
  along the interior scales with the common A coefficient. Hence $\xi=\xi_P>0$,
  $z_\varphi^2=\xi\,1$ on the entire vacuum space and $v^2=\xi$ almost everywhere.
  The spatial energy estimate remains necessary for the radial primitive later in
  Descent. P enters as an auxiliary test only.

In particular this argument does **not** import Nonvanishing (11),
Sector (2), Uniform, exponential Connected (1), or Taylor coefficients
of the mean. It also works directly from the soft estimates below and
the other indicated local inputs without a comparison of chiral pairs.
The [corrected magnetic source review](../actual_corrected_common_gap_original_antecedents_20261231/magnetic-Pair-Band-Functional-Nonvanishing.md)
and [operator review](../actual_corrected_common_gap_original_antecedents_20261231/corrected-common-sector-and-Uniform-catalog.md)
distinguish local implications from re-establishing their hypotheses.
The corrected arguments supply the placement and simultaneous limits in
the high expansion and the square from the stated inputs. Their local bounds,
the separated Ring theorem, magnetic comparison, remaining Descent and Curl
estimates must still hold on that very same corrected physical family.

Fix one good sector and suppress its index $\lambda$ on $H$. Write
$P_E=1_{[0,E]}(H)$. In the Euclidean conventions of Sector (4) use
$$
 D_{\alpha\beta\gamma}
 =\Pi\left(\partial_\alpha\Theta_{\beta\gamma}
       -\frac{3\varsigma}{8}\partial_\gamma\mathcal C^3_{\alpha\beta}\right),
 \qquad \mathcal C^3=*dR .
$$
Here $\Theta$ is the symmetric stress tensor, $R$ the axial current, $\varsigma$ the fixed orientation sign,
and $\Pi$ antisymmetrizes the first two slots with factor $1/2$ and
removes the three-form and trace. We need **all** components. In real
time keep the entire continued tensor (factor $-\mathrm i$ for each
lower time slot replacing a 4) and its adjoint. In Sector (3) the
two contributions are $-1/2-1/4=-3/4$ and $1/2+1/4=3/4$ for the
opposite polarization. The two polarizations generate both hook
summands. The opposite curl has the adjoint bounds there. Each charge
preserves $P_E$ and costs at most $c\sqrt E$ on it, also after a
transfer cutoff since the charges commute with translations. Thus
the $o(E^{9/2})$ curl bound and the small-transfer bound of Curl
locality give Sector (5) for the full tensor. With $B(E)$ the maximum
of the norms $\|P_E D_I(0)P_E\|$ over components and adjoints,
$$
 \frac{B(E)}{E^5}\longrightarrow0,\qquad
 \max_I\|P_E(D_I)_{\le t}P_E\|\le c E^{7/2}t^{3/2},
 \qquad 0<t\le E\le E_* .                                      \tag{1}
$$
The low cutoff is the smooth transfer cutoff there. Each component
is a derivative, so the shrinking cutoff applied to a fixed bounded
compression costs at most a constant times its radius on the
undifferentiated field. There is no missing zero-transfer term.
No Hermitian projection will have to be inverted.

## 2. A single field between two long heat factors

We prove for every positive integer $M$, with sector-dependent constants,
$$
             B(E)\le C_M E^{5+M}\quad(0<E\le1),\qquad
 \|e^{-rH}D_I(0)e^{-rH}\|\le C'_M r^{-5-M}\quad(r\ge1).            \tag{2}
$$
In this section $R$ as a length is distinct from the axial field.
Use the real-time test $L_R(a)=-\int\chi_R C^{\alpha\beta\gamma}
D_{\alpha\beta\gamma}$ of Sector §2 for each coordinate vector $a$.
Its profile is a fixed smooth compact function of $x/R$. Equation (7)
there applies unchanged to the full tensor. Indeed the axial term
reduces to $-\int d\chi_R\wedge dw\wedge R_{\rm axial}$ times a fixed
scalar, spacelike to any fixed compact local insertion for large $R$.
This holds separately for complex coefficients. The stress term is
unchanged. Hence the commutator with a compactly smeared $D_I$ is a
translation derivative up to a phase, by the local charge argument
in Sector §2. We use this commutator only on real-time local fields.

Let $G(E)$ be the corresponding maximum for first derivatives. Below
$t$ use (1). Above $t$ divide on a finite cover of each transfer annulus
by a derivative component bounded below in modulus by a fixed fraction
of the radius. The smooth inverse multipliers have kernel norms in
$L^1$ bounded by $c/(2^j t)$ at radius $2^j t$ by dilation. Their sum is
bounded by $2c/t$. Translations preserve the compression norm. Thus
$$
 B(E)\le cE^{7/2}t^{3/2}+cG(E)/t,\qquad
 b(E):=\frac{B(E)}{E^5}\le c\left(\frac{G(E)}{E^6}\right)^{3/5}.    \tag{3}
$$
For $0<z=G(E)/E^6\le1$ take $t/E=z^{2/5}$, giving
$(t/E)^{3/2}=z^{3/5}=zE/t$. For $z=0$ let $t$ decrease to zero.
For $z>1$ use boundedness of $b$ near zero.

Take endpoints in $P_{E/2}$ and $R=L/E$ with $L\ge4$ and $E$ small.
Mollify $D_I$ by a compact approximate identity of unit $L^1$ norm in
a fixed ball. In both orders in its commutator with $L_R$, intermediate
energies at most $E$ cost $cR^4 B(E)^2$. On $(2^j E,2^{j+1}E]$,
$j\ge0$, the absolute time transfer on the $L_R$ leg is at least
$2^{j-1}E$. Insert a smooth multiplier equal to one there and zero
below $2^{j-2}E$ in absolute value. The cut test has $L^1$ norm at
most $C_N R^4(L2^j)^{-N}$ for each $N$. Indeed after scaling by $R$
the transfer tail starts at $2^{j-2}L$, so the integrals of the
Schwartz transform and its first six derivatives on the tail have
that decay. Integration by parts gives the integrable space-time
weight $(1+|x/R|^2)^{-3}$. Equation (1) and polynomial energy bounds
give $B(2^{j+1}E)\le c E^5 2^{m(j+1)}$ for some $m\ge5$, using the
fixed lower bound $E_*$ on the argument in the high-energy case.
The same estimates allow the point limit, by norm continuity of
translations on each bounded band and summation for $N>2m$. Therefore
$$
 \begin{aligned}
 G(E/2)&\le c R^4 B(E)^2+
 C_N R^4 E^{10} L^{-N}\sum_{j\ge0}2^{2m(j+1)-Nj},\\
 G(E/2)/E^6&\le c L^4 b(E)^2+C_N L^{4-N},\\
 b(E/2)&\le c L^{12/5} b(E)^{6/5}+C_N L^{(12-3N)/5}.             \tag{4}
 \end{aligned}
$$
The last line applies (3) at $E/2$, absorbing $2^{18/5}$.

Use energies tending to **zero**. For a requested $M\ge1$ take
$E_n=E_0 2^{-n}$, $L=L_0 2^{\delta n}$, $\delta=M/24$, and
$N>\max(2m,24,(12+5M/\delta)/3)$. Induct on
$b(E_n)\le c_0 L_0^{-12}2^{-Mn}$. Dividing the two terms of (4) by
the target at $n+1$ gives the respective bounds
$$
 c\,2^M c_0^{1/5}2^{(12\delta-M)n/5},\qquad
 C_N2^M c_0^{-1}L_0^{(72-3N)/5}2^{(M+(12-3N)\delta/5)n}.
$$
Both exponents in $n$ are negative. Choose $c_0$ small, then $L_0$
large to bound each ratio by $1/2$, then $E_0$ small by (1).
For $E_{n+1}<E\le E_n$, $B(E)\le B(E_n)$ and $E_n<2E$.
This proves the first bound in (2), enlarging the constant up to 1.

For the heat factors split each side into $[0,1/r]$ and
$(2^{j-1}/r,2^j/r]$, $j\ge1$. If the larger index is $j\ge1$,
one factor costs at most $\exp(-2^{j-1})$ and both endpoints lie
in $P_{2^j/r}$. Using $B(F)\le C_M F^{5+M}(1+F)^m$ for all $F>0$
gives the upper bound
$$
 C_M r^{-5-M}
 \left(1+\sum_{j\ge1}(2j+1)e^{-2^{j-1}}2^{(5+M)j}(1+2^j)^m\right).
$$
This proves (2). Spatial translations cost one and Euclidean
recovery of any component only undoes the fixed slot phases.

## 3. Moving an entire cluster, with all its internal diagonals

For $n\ge2$ take a product of tests supported in translates of fixed
cubes. Denote by $R$ the diameter of their centers. Take $R$ large.
An axis of spread at least $R/2$ has a consecutive gap
$g\ge R/(2(n-1))$. In that axis direction $a$ translate the upper
group $A$ by $sa$, $s\ge0$, leaving the lower group fixed. Let $x_i$
be the moving or fixed centers at this value of $s$, $r=g+s$, and take
one moving center as origin in the following test. The diameter is
at most $R+s\le2(n-1)r$ and every cross distance is at least $r$.

Use a smooth bump $\zeta$ equal to one on the ball of radius $1/8$,
supported in the ball of radius $1/4$. With Euclidean indices put
$$
 \begin{aligned}
 \chi(x)&=1-\prod_{i\in A}(1-\zeta((x-x_i)/r)),&
 V_\beta&=|x|^2a_\beta\chi/6,\\
 B_{\alpha\beta}&=\partial_\alpha V_\beta-\partial_\beta V_\alpha,&
 w_\beta&=\partial_\alpha B_{\alpha\beta},\\
 C_{\alpha\beta\gamma}
 &=\tfrac12(3\partial_\gamma B_{\alpha\beta}
          -\delta_{\alpha\gamma}w_\beta+\delta_{\beta\gamma}w_\alpha).
 \end{aligned}                                                     \tag{5}
$$
On the unit plateau $B_{\alpha\beta}=(x_\alpha a_\beta-x_\beta a_\alpha)/3$,
$w_\beta=(4-1)a_\beta/3=a_\beta$ and $C=0$. Where $\chi$ vanishes
locally all three vanish. Thus the support of $C$ stays at least
$r/8$ from **every** center, has volume at most $c_n r^4$ and
$\|\partial^k C\|_\infty\le c_{n,k}r^{-k}$, since $|x|\le c_n r$
there. For large $R$ the separation from the enlarged test boxes is still
at least $r/16$.

Antisymmetry gives $\partial_\beta w_\beta=0$.
The cyclic sum of derivatives of $B=dV$ vanishes, so the cyclic
sum of $C$ is zero, and
$\partial_\gamma\partial_\gamma B_{\alpha\beta}
=\partial_\alpha w_\beta-\partial_\beta w_\alpha$. Hence
$$
 \begin{aligned}
 C_{\alpha\beta\alpha}&=(3-4+1)w_\beta/2=0,\\
 \partial_\alpha C_{\alpha\beta\gamma}
   &=(3\partial_\gamma w_\beta-\partial_\gamma w_\beta
            +\delta_{\beta\gamma}\partial_\alpha w_\alpha)/2
     =\partial_\gamma w_\beta,\\
 \partial_\gamma C_{\alpha\beta\gamma}
   &=\big(3(\partial_\alpha w_\beta-\partial_\beta w_\alpha)
        -\partial_\alpha w_\beta+\partial_\beta w_\alpha\big)/2
     =\partial_\alpha w_\beta-\partial_\beta w_\alpha .
 \end{aligned}                                                     \tag{6}
$$
In particular $\Pi C=C$. Upon moving both derivatives onto $C$ the
test on $R_\delta$ from its axial part in $D(C)$ is
$-\tfrac{3\varsigma}{8}\epsilon_{\alpha\beta\kappa\delta}
\partial_\kappa(\partial_\alpha w_\beta-\partial_\beta w_\alpha)=0$.
These derivatives are on the collar. No integration by parts with a
current crossing a spectator is used.

Write $E_s$ for the product on the moving side and $F$ for the rest,
including the original graded shuffle. On profiles $f_i(x-sa)$ the
$s$ derivative is the negative common profile derivative on $A$.
By Ward (2), symmetry of $\Theta$ and (6),
$$
 \begin{aligned}
 \frac{d}{ds}\omega_\lambda(E_s F)
 &=\omega_\lambda\big(\Theta_{\gamma\beta}(a_\beta\partial_\gamma\chi)
                          E_s F\big)\\
 &=\omega_\lambda\big(\Theta_{\gamma\beta}(\partial_\gamma w_\beta)
                          E_s F\big)\\
 &=-\omega_\lambda\big(D_{\alpha\beta\gamma}(C_{\alpha\beta\gamma})
                          E_s F\big).                              \tag{7}
 \end{aligned}
$$
Indeed $w-a\chi$ vanishes near both groups and stress conservation
applies off the insertions. The test is chosen **after** taking the
derivative at each $s$. The first line uses the full original plateau,
including all coincident points within $E_s$ or $F$. It would not
suffice to prove (7) on a configuration of distinct points alone.

Here is how to apply (2) uniformly on this collar, even when the
spectator boxes overlap in Euclidean time. For a point $y$ in the
collar consider the $n$ unit directions from each $x_i$ to $y$.
Some unit vector has nonzero scalar products with all of them,
since finitely many proper hyperplanes cannot cover the sphere.
By a finite open cover of $(S^3)^n$ there is a **finite** choice of
proper rotations and a constant $c_n>0$ such that one puts $y$
at time distance at least $c_n r$ from all the boxes, decreasing
$c_n$ for their bounded widths. The same works on a small fixed
cube about $y$. Split the collar into such patches with a nonnegative
partition of unity. Its members sum to one also in the absolute estimate.

Apply Fibers (6) and [Covariance (5)](overlap_full_action_covariance_dec26.md).
On the spectators this includes the triangular contact changes in raw
coordinates. They factor across separated blocks and cost only finitely
many extra derivatives at fixed labels. On the isolated slot use
$\partial\Theta$ and $\partial^2 R$ as **test derivatives** of the low
singletons, with the ordinary rotation law of
[Algebra (38)](overlap_supercharge_algebra_dec25.md),
[Cubic rotations §3](overlap_cubic_rotations_dec26.md) and
[Symmetry, Theorems 1–2](overlap_schedule_symmetry_dec26.md).
No independent rotation assertion for a new weight-five column is
needed. By [Sectors §4, (1a)](overlap_schedule_sectors_dec26.md)
and Fibers §3, the isolated insertion is the continued sharp-time
form between heat factors. Its time derivatives can be taken there
by the energy bounds and the open margins. Group the spectator
intervals separately on each side as in Tempered (1)–(2), joining
gaps at most one. Each resulting slab has bounded width, and its
operator norm has the fixed translated test bound. The isolated
slot retains two heat lengths at least $c_n r/2$, with a spare
length inserted on the vacuum when it is outermost. All other
heat contractions have norm at most one.

Consequently (2) bounds the point integrand apart from $C$ by
$C_{\lambda,I,M}r^{-5-M}\prod_i\|f_i\|_{C^{r_0}}$. Integrating on
the collar costs at most $c_n r^4$. At fixed initial boxes the
two-group limit at $s=\infty$ is the product of their sector moments
by Tempered (4), using only strong convergence of $e^{-tH}$ to the
rank-one vacuum projection. In the chosen axis the two groups have
fixed internal geometry throughout this limit. Thus
$$
 \begin{aligned}
 |\omega_\lambda(E_0 F)-\omega_\lambda(E_0)\omega_\lambda(F)|
 &\le C_{\lambda,I,M}\prod_i\|f_i\|_{C^{r_0}}
                  \int_0^\infty(g+s)^{-1-M}\,ds\\
 &= C_{\lambda,I,M}\frac{g^{-M}}{M}\prod_i\|f_i\|_{C^{r_0}} .        \tag{8}
 \end{aligned}
$$
The same bound holds for every sublist crossing this split with the
**original** $g$. Sublists on one side already agree with the factored
series. In the normalized sector series $Z_\lambda$ replace each
moment by its factored value, keeping the marked permutation signs.
The two even factors have logarithm the sum of their logarithms,
with zero coefficient involving both sides. In each partition term
of the original logarithm telescope one block at a time. Each
difference uses (8), all other blocks use Tempered (2). For bounded
$R$ use only the latter. Fourier series on slightly enlarged fixed
boxes as in Tempered §2 turn the product bound into
$$
 |(\log Z_\lambda)(I)(\Phi)|\le C_{\lambda,I,M}
 (1+R)^{-M}\|\Phi\|_{C^{nr_0+4n+2}} .                             \tag{9}
$$
Indeed a product mode costs at most $(1+|\ell|)^{nr_0}$, and the
remaining decay $(1+|\ell|)^{-4n-2}$ is summable in $4n$ dimensions.
A fixed local change by the finite partition rule preserves the bound
on connected coefficients. In a source substitution the new logarithm
is the old logarithm on merged slots plus the local scalar. Only
intersecting boxes merge, changing diameter by a bounded amount,
and a single total-diagonal term has bounded diameter.

Anchor one box by translation invariance. For any requested moment
order $k$ take $M>4(n-1)+k+1$. The relative box sum is bounded up to
a constant by
$$
             \sum_{j\ge0}(1+j)^{4(n-1)+k-M}<\infty .                \tag{10}
$$
Derivatives of coordinate monomials on each box obey the same bound
as the monomials with this weight. Thus the reduced Taylor jets exist
on the conserved plane at every finite order. This last step uses
only polynomial moments. There is no analyticity or convergence claim
for the infinite Taylor series and no estimate uniform in $\lambda$.

## 4. One system for all mixed lists

Here and below use the following parts of the pinned earlier proofs.
From [Subtraction §1](overlap_gap_ward_subtraction_dec27.md) use the
initial equivariant changes, finite degree and parity rules and stress
plateau (1)–(3). From [Null directions §§1–4](overlap_gap_ward_null_dec27.md)
use the off-shell injections, inverse, flow and (7)–(8).
These calculations start with the original equations, before the
Taylor subtraction in Subtraction §§2–4. In particular they require no
numerical prescription from Connected. Keep the specified low field
contacts, symmetric stress representative and derivative declarations.
When a declared total derivative is moved onto its test its own sign
is retained. All original independent columns are still available.

For clarity, the projected injection of $V_{w-2}$ into $V_w$ in
Null directions §1 is made **before** the equation quotient.
Use its invariant complement and the resulting $v[j]=v+n_j(v)$ of
weight $\Delta+2j$ for a base column $v$ of weight $\Delta$, $v[0]=v$.
For a source $y$ in the selected null directions the original identity is
$(\partial_y-\partial_{X_y})Z=b_y Z$. Along the flow
$\dot\phi_t=y-X_y[\phi_t]$, $\phi_0=x$, $\dot r_t=-b_y[\phi_t]$,
$r_0=0$, the derivative of $e^{r_t}Z[\phi_t]$ is zero. Both right-hand
corrections have at least one spectator. Thus this is a finite recursive
change on each list, also with exterior, with identity singleton.
After this change $Z^\circ$ depends on the sum of the sources of the
different levels of each base column. This reasoning holds in each
sector with the **same** contact coefficients. This is the local
substitution to which the paragraph after (9) applies.

For the ordered incident sublist $A$ put
$w_A=4+\sum_{i\in A}(\Delta_i-4)$, $w'_A=w_A+2\sum_{i\in A}j_i$.
Write $s=1/2$ for either current and $s=1$ for stress. With $k$ the
total order on the incident tests and the variation profile after
Leibniz expansion, replace each output $v$ by the level in Lift (1),
$$
 j=\sum_{i\in A}j_i+\frac{w_A+s-\Delta-k}{2},\qquad
 \Delta+2j+k=w'_A+s .                                             \tag{11}
$$
The excess is even and nonnegative by Null directions (8).
Keep the original tensor and the sign of moving $A$ to the front
in internal order. For homogeneous slots this sign is
$(-1)^{\sum_{i\in A,\,l\notin A,\,l<i}|F_i||F_l|}$ with the left
odd parameters kept in their original order. Use the even marked
convention for compositions. With $\xi$ now the divergence direction
of Lift (unrelated to the separated pair), $X^\circ,b^\circ$ the
lifted field and numerical terms, the sum property gives
$$
 \mathfrak d^\circ=\partial_\xi-\partial_{X^\circ},\qquad
 \mathfrak d^\circ Z_\lambda^\circ=b^\circ Z_\lambda^\circ,\qquad
 \mathfrak d^\circ\log Z_\lambda^\circ=b^\circ .                   \tag{12}
$$
This is a formal logarithm at continuum constant term one. No individual
Pfaffian, unnormalized density or mixed microscopic law is logged.

For each spectator list $I$ take degrees through $h=w'_I+s$ in (12).
Merging $A$ with the incident profile gives the child budget
$$
 \Delta+2j+\sum_{i\notin A}(\Delta_i+2j_i-4)
 =w'_A+s-k+\sum_{i\notin A}(\Delta_i+2j_i-4)=h-k .
$$
The divergence slot with $l$ internal derivatives has budget
$w'_I+3+s-l-4=h-1-l$ and multiplier degree $1+l$.
For a homogeneous multiplier $P_k$ and the linear addition $L$
of incident momenta **including the profile**, each degree $d$ of
the child contributes degree $k+d$ or zero. With negative truncations
empty this gives for the corresponding connected coefficient $W_\lambda$
$$
 [P_k(p) W_\lambda(Lp)]_{\le h}
       =P_k(p)[W_\lambda]_{\le h-k}(Lp).                            \tag{13}
$$
The pullback here is also justified directly on test distributions.
Splitting the merged position back into its incident labels is
restriction of the tests to the diagonal. An exponential there has
the sum of their momenta, and polynomial differentiation at zero is
allowed by (10). The numerical right side has degree at most $h$.
For the empty list it vanishes by centering and translation invariance.
These are exactly [Sector jets (2)–(4)](overlap_gap_ward_sector_jets_dec28.md)
with (9)–(10) above replacing its (1).

**Simultaneous choice.** Resolve each real and imaginary component
into coordinates on the conserved planes. Use one unknown $u_i$ for a
base-list coefficient of a given homogeneous degree in **all** uses of
(13), including all raised levels. Use the marked permutation relations
and zero odd numbers in these coordinates. Fix bases of the finite
spaces at each weight and degree. There are countably many rows of
finite support $a_r$, with real right sides $b_r$, from (12)–(13).
In each good sector the actual jets $w_i(\lambda)$ solve these rows.
Adjoin the unit coordinate rows $e_i$ for **singletons** with right
side zero. These extra rows need not hold separately in each sector.

To see consistency take any finite dependence
$\sum_r c_r a_r+\sum_{i\ {\rm singleton}} d_i e_i=0$.
Evaluation on the sector jets gives
$$
 0=\sum_r c_r b_r+\sum_{i\ {\rm singleton}}d_i w_i(\lambda),\qquad
 0=\sum_r c_r b_r+\sum_{i\ {\rm singleton}}d_i
                                      \int w_i(\lambda)\,d\mu(\lambda)
   =\sum_r c_r b_r.                                               \tag{14}
$$
Only the last finite singleton combination and constants have been
integrated. Singleton values are measurable and integrable on a unit
test by Fibers (4) and Tempered (1), with mean zero by the original
centering. Hence the prescribed values give a linear functional on
the span of the rows inside the direct sum of coordinate lines. Extend
it by going through the coordinate vectors in order, assigning zero
when one is outside the current span and otherwise retaining its forced
value. Every vector has finite support, so the union of these domains
is the direct sum. Reading that functional on $e_i$ gives one solution.
This is an existence argument. Membership in the span of **all** the
rows is not a claim of a finite stopping rule for finding counterterms.

Finally apply [Sector jets (6)](overlap_gap_ward_sector_jets_dec28.md).
The rows are equivariant under the lifted proper signed axes, charge
modulo four and reflection with order reversal, by the choices made
before (11). Conjugation acts real linearly. If $A\rho(g)=\sigma(g)A$
and $\sigma(g)b=b$ for the full system, then
$A(|G|^{-1}\sum_g\rho(g)u)=|G|^{-1}\sum_g\sigma(g)b=b$.
The zero singleton rows are preserved. No sector symmetry of the
individual jets was used.

## 5. All orders, null contacts and the measured product

At every indexed list assemble these same averaged coefficients through
$w'_I$ into $u$, with zero empty term. Each polynomial on the conserved
plane represents derivatives on the total diagonal with the same order
bound, as in [Connected §2](overlap_gap_ward_connected_dec27.md) using
only the polynomial identification. The inverse of Null directions (2)
costs at most the weight lost at each slot in extra test derivatives.
Thus the numbers on the original columns have the allowed orders. For
**every** permitted exterior, (12)–(14) give the following replacement
for the mean in Lift (3) and the proof of Lift (5),
$$
 \begin{aligned}
 Z'[\eta;W_{\rm ext}]&=e^{-u[\eta]}Z^\circ[\eta;W_{\rm ext}],\\
 \mathfrak d^\circ u&=b^\circ,\qquad
 \mathfrak d^\circ Z'=e^{-u}(b^\circ-\mathfrak d^\circ u)Z^\circ=0 .
 \end{aligned}                                                    \tag{15}
$$
On a finite list the exponential uses disjoint even blocks of size
at least two, with inverse given by $+u$. It respects restriction and
separation. On opposite open reflection halves the changes are
conjugate and no block can meet both, so the reflected quadratic form
is the old form evaluated on the changed words.

In particular this solves the two coupled constraints of the
[plateau audit §12](../actual_E09_E11_E13_source_confluence_20261231/gap-free-polynomial-contact-systems-and-actual-plateau-obstruction.md).
On a constant profile near all incident positions the distinguished
derivative in the **local number** vanishes. Equation (15) imposes
$-\partial_{X^\circ_{\rm plat}}u=b^\circ_{\rm plat}$, including the
terms at lower spectator degrees. We did not set the old right side
to zero by vacuum annihilation. For the selected equation directions,
writing $[u(v,I)]$ for the common base coefficients before truncation,
$$
 \begin{aligned}
 \partial_{n_j(v)} Z'
 &=-(\partial_{n_j(v)}u)Z',\\
 (\partial_{n_j(v)}u)(I,\mathbf j)
 &=[u(v,I)]_{\le w'_{v,I}+2j}-[u(v,I)]_{\le w'_{v,I}},
 \end{aligned}                                                    \tag{16}
$$
where $w'_{v,I}$ uses $v[0]$. Here the distinguished test is included on both
sides. The minus sign restores precisely the lost band when eliminating that direction. More generally a proper
null operator with field direction $D$ and number $b_D$ before (15)
has number $b_D-\partial_D u$ afterwards. This includes constant
insertions in the field direction. It would be incorrect to set
each such number separately to zero.

For two even marked rows with directions $D_i=\xi_i-X_i^\circ$,
the two second derivatives cancel and
$$
 [\partial_{D_1},\partial_{D_2}]Z'
   =\partial_{\partial_{D_1}D_2-\partial_{D_2}D_1}Z'=0,\qquad
 \partial_{\partial_{D_1}D_2-\partial_{D_2}D_1}u
   =\partial_{D_1}b_2^\circ-\partial_{D_2}b_1^\circ .              \tag{17}
$$
Thus the complete combination of equation contacts is accounted for
even when individual terms in it have nonzero numbers. Indeed if the
old bracket is decomposed into proper rows with coefficient functions,
the first-order field directions combine with those same coefficients,
and applying the old bracket to $Z^\circ[\eta;1]$ fixes the combined
number since the empty-exterior series has unit constant term. Here
the variation profiles are also sources in
[Null operators, Theorem 2(a), (8)–(10)](overlap_schedule_null_operators_dec26.md).
No series with an arbitrary exterior needs to be invertible.
Subtracting the second identity of (17)
gives zero. Repetition differentiates earlier coefficient functions
as well as tests, proving the assertion for arbitrary finite words.
Removing the odd markers gives the anticommutator for two odd rows.
For example with left odd parameters $\epsilon_1,\epsilon_2$,
$[\epsilon_1 Q_1,\epsilon_2 Q_2]=-\epsilon_1\epsilon_2
(Q_1 Q_2+Q_2 Q_1)$. Nested separated plateaux retain the original
translation coefficient by Lift §3, since the inner singleton and
the action between separated blocks are unchanged.

Use (15) and (16) at every occurrence of Lift (3) and (7) in
[Measured (1)–(6)](overlap_gap_ward_measured_dec27.md),
[Ordered (1)–(5)](overlap_gap_ward_ordered_dec27.md) and
[Joint ordered §§1–end](overlap_joint_currents_ordered_dec28.md).
This includes complementary lists before the $q_4,q_{7/2},q_3$
replacements and the final $Z'(\mathcal M F)$. At fixed list there
are only finitely many terms, with constants independent of the
measured Borel test, the cutoff and the period. Thus every estimate
passed through this change costs a finite sum of the corresponding
old seminorm bounds times absolute coefficients. The entire measured
coefficient remains even if all polynomial positions collapse to
numbers. Keep the independent six-run $Y$ rows, the mixed curvature
$\Lambda_N$ and its inverse exponential prescription, the ordered
undivided variations and all zero-density strata. The original
angle, charge, gauge, anomaly and index rules are unchanged. For
the cutoff-first vacuum choice retain the [common-zero correction](vacuum_pressure_common_zeros.md).
The other analytic and microscopic hypotheses of those proofs
remain necessary.

This constructs the joint normalization on the specified independent
columns with the allowed equation changes. It gives no scalar-only
result on a prescribed equation quotient. No conclusion about a mass
threshold is needed. The finite [check](check_ward_rapid.py) covers
(3)–(6) and examples of (13)–(17). The estimates above are analytic arguments.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
