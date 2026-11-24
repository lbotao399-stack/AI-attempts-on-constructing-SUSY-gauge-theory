# Exact marked histories in the existing global and local joint norms

**24 November 2026. Human operator: Li Botao. Author: GPT-6 Astra Pro,
quartic agent. Task: [Issue 27](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/27).**

This proves the global bridge for complete complement labels under the
actual normalized gauge and Majorana kernels. It uses the existing C10
global exterior density norm and the existing C11 local analytic
coefficient norm. It neither substitutes a chart bound into a compact
supremum nor assumes that a correlated gauge reference factors.

The exact reference is
[exact_reference_transport.md](../../stage35_followup_20261124/kernel_normalization/exact_reference_transport.md).
The non-Gaussian inputs retain the
[complete compact interaction algebra](../../stage40_followup_20261124/extraction/global_compact_interaction_algebra.md),
the [stabilized all-depth reference](../extraction/global_stabilized_majorana_reference.md),
its [strong individual coefficient envelopes](../extraction/strong_compact_inverse_envelopes.md),
and the [precompact Majorana forest](majorana_forest_before_compact_integration.md).
The uniform local Gaussian interface is
[all_depth_finite_covariance_core.md](all_depth_finite_covariance_core.md).

The global marked-history theorem below is unconditional for the exact
blocking map. Its local scale corollary applies at every stage where
the actual current input satisfies the independently specified complete
interaction hypotheses. Proving that previous outputs satisfy those
hypotheses is C15; constructing the physical coupling trajectory is C16.

## 1. Exact complete region labels on the original real integral

At step \(j\), use the original fine and coarse gauge fields and every
forest Haar variable. First fix one real coarse base and its original
local integration staircase, exactly as in the compact contour proof.
Use its one fixed coarse chart and its corresponding real GOOD/BAD
partition. For every output cell \(x\), write its
two measurable indicators as \(\mathbf1_{{\rm GOOD},j,x}\) and
\(\mathbf1_{{\rm BAD},j,x}\). They satisfy, pointwise,
\[
  \mathbf1_{{\rm GOOD},j,x}
       +\mathbf1_{{\rm BAD},j,x}=1,\qquad
  0\le\mathbf1_{{\rm GOOD},j,x},\mathbf1_{{\rm BAD},j,x}\le1.
\tag{1}
\]
Their field dependence may be correlated and may involve the actual
coarse mean. Their only needed restriction here is independence of
the fine fermions and every formal physical source.

For the guarded construction, the real small-displacement contour map
has positive Jacobian and is a bijection of the full compact cycle.
In the left Maurer--Cartan frame its derivative is \(I+J\), with row
perturbation less than one; equivalently any intervening adjoint
rotation has determinant one. Along the stated homotopy this is a
local orientation-preserving diffeomorphism of degree one. The fixed real cutoff in its original
coordinates therefore defines an actual measurable partition of the
original real integral by inverse image. Its forest orbit variables
remain. The complex-coarse continuation of the marked integral is
the separate fixed-domain contour construction.

Outside the proved coarse chart, any measurable completion of this
partition can be used; for example mark every output cell BAD there.
This completion is only a definition of labels. Their sum is still
the original full integral. No small local analytic bound is claimed
for that completed exterior partition.

Make this choice once for each step of a marked history. The resulting
global real measurable marks are used throughout (2)--(12). A different
frozen coarse base can define a different marked partition. No globally
holomorphic marked function is inferred by gluing those different
partitions on overlapping charts. The unmarked output, obtained by
setting every label to one, is the same exact physical output in all
charts.

Introduce one independent commuting bookkeeping mark \(t_{j,x}\) per
cell and set
\[
 P_j(U,\bar U;t_j)=
   \prod_x\left(\mathbf1_{{\rm GOOD},j,x}
                   +t_{j,x}\mathbf1_{{\rm BAD},j,x}\right).
\tag{2}
\]
These marks do not alter the physical source list. Setting all of them
to one gives exactly one. The coefficient of a specified product of
marks is the exact region of configurations with precisely those bad
cells. Its original compact configurations, topology, and field degrees
are unchanged.

At any positive common mark radius \(w_j\), the complete scalar
coefficient norm of (2) is exactly
\[
 \|P_j(U,\bar U;\cdot)\|_{w_j}
   =\prod_x\left(\mathbf1_{{\rm GOOD},j,x}
                       +w_j\mathbf1_{{\rm BAD},j,x}\right).
\tag{3}
\]
In particular this norm is exactly one at \(w_j=1\). If
\(w_j=e^{\delta_j}\), with \(\delta_j\ge0\), it is at most
\(e^{\delta_j V_{j+1}}\), where \(V_{j+1}\) is the actual number
of output cells.

## 2. The actual correlated reference and the full source contraction

Keep the exact scalar reference densities \(\pi_j\) relative to product
Haar from the reference-transport theorem:
\[
 \pi_0=1,\qquad
 \pi_{j+1}(\bar U)=\int dU\,\pi_j(U)K_j(\bar U\mid U),
 \qquad
 d\nu_j(U\mid\bar U)
   =\frac{\pi_j(U)K_j(\bar U\mid U)}{\pi_{j+1}(\bar U)}\,dU.
\tag{4}
\]
The full normalized averaged-path kernel occurs in (4), including its
denominator at vanishing path average. The strictly positive finite
density \(\pi_{j+1}\) is the same on both sides of the identity.
The probability \(d\nu_j\) need not factor over any cells.

Use the invariant full reference Majorana Gaussian with covariance
\(C^{-1}/2\). Its exact conditional variables are
\[
 \lambda=3^{-1/2}Q_j^\dagger\chi+\zeta,\qquad
 \mathbb E\zeta\zeta^T
       =\left(\frac12I-\frac16Q_j^\dagger Q_j\right)C^{-1}.
\tag{5}
\]
Every fine Majorana coordinate remains in this nonsingular covariance.
The full C10 exterior norm, with retained radius two and the given
positive original-source radii, obeys
\[
 \left\|\mathbb E_\zeta F(3^{-1/2}Q_j^\dagger\chi+\zeta,\eta)\right\|
       \le\|F\|,
 \qquad \frac2{\sqrt3}+\frac1{\sqrt2}<2 .
\tag{6}
\]
Extend that same norm by the complete absolute coefficient sum in the
commuting marks. This is the existing permitted marked coefficient
algebra, not a new gauge norm.

For any complete incoming density, including earlier history marks,
the exact marked operator is
\[
 {\cal T}_j(t_j)\rho
   =\int d\nu_j(U\mid\bar U)\,
         P_j(U,\bar U;t_j)\,
       \mathbb E_\zeta
          \rho(U,3^{-1/2}Q_j^\dagger\chi+\zeta;\eta).
\tag{7}
\]
All forest variables and all source contacts stay inside this common
integral. There is no physical retained Pfaffian denominator.

Submultiplicativity, (3), (6), and positivity of (4) give
\[
 \boxed{\displaystyle
 \|{\cal T}_j(t_j)\rho\|_{\rm C10;\,w_j=1}\le\|\rho\|_{\rm C10},
 \qquad
 \|{\cal T}_j(t_j)\rho\|_{\rm C10;\,w_j=e^{\delta_j}}
          \le e^{\delta_jV_{j+1}}\|\rho\|_{\rm C10}.}
\tag{8}
\]
The proof takes the complete source and mark coefficient norm before
the compact supremum. For example, for fixed real \(\bar U\), summing
the norms of all region coefficients is bounded by the integral of
their positive indicators times the original coefficient majorant.
Those indicators sum to one pointwise. Taking the supremum over
\(\bar U\) afterwards therefore does not introduce a factor equal
to the number of possible regions.

## 3. Every complete history and the exact extensive factor

Iterate the actual operators (7), with the true changing references
(4). On a finite exact history of \(J\) steps, let
\[
 \rho_J(t)={\cal T}_{J-1}(t_{J-1})\cdots{\cal T}_0(t_0)\rho_0.
\tag{9}
\]
This is one complete polynomial in all region labels and all original
and retained Grassmann variables. Setting all labels to one gives the
actual physical blocked density. Setting all labels to zero gives its
actual history with no BAD region. Every other coefficient is retained.

For the actual volumes \(V_j=81^{J-j}V_J\), equation (8) proves
\[
 \boxed{\displaystyle
 \|\rho_J(t)\|_{\rm C10}
       \le\|\rho_0\|_{\rm C10}
                 \exp\left(\sum_{j=0}^{J-1}
                              \delta_j V_{j+1}\right).}
\tag{10}
\]
At unit mark radii the complete history costs no additional factor.
The global norm is still the extensive physical density norm; it has
not been converted into a normalized observable bound.
In particular the sum of all nonempty BAD histories, and hence the
actual difference between the full density and its all-GOOD-history
density for this fixed partition, has norm at most
\(\|\rho_0\|_{\rm C10}\). The pointwise exhaustive partition proves
this directly; there is no additional factor \(J\) from separately
summing possible first bad steps.

If \(\|\rho_0\|_{\rm C10}\le e^{k_0V_0}\), a sufficient envelope
\(e^{k_JV_J}\) is determined by
\[
 k_{j+1}=81k_j+\delta_j,\qquad
 \boxed{\displaystyle
       \frac{k_J}{81^J}
           =k_0+\sum_{j=0}^{J-1}81^{-j-1}\delta_j.}
\tag{11}
\]
Thus even the fixed choice \(w_j=e^\delta>1\) gives the exact bound
\[
                   k_J/81^J
                \le k_0+\frac{\delta}{80}(1-81^{-J}).
\tag{12}
\]
For a specified history with bad sets \(B_j\), (10) additionally
bounds its entire source coefficient density by the right side of
(10) multiplied by \(e^{-\sum_j\delta_j|B_j|}\).
This is a weighted extensive envelope, not a physical probability or
a local rarity estimate.

The bare Wilson input is an actual member of the global C10 domain.
For example the eight hopping terms and the diagonal term give the
safe full-space bound \(\|D_W(m)\|\le12+|m|\).
Its density relative to the invariant reference includes the exact
factor \(2^{6V_0}\), and its full quadratic exterior norm is at most
\[
              24(14+|m|)V_0 .
\tag{13}
\]
The Wilson gauge factor has modulus at most one on every real compact
field. If the prescribed original source rows satisfy
\(\sum_l\rho_l\|F_l\|_2\le J_\eta V_0\), their full source polynomial
costs at most \(e^{2J_\eta V_0}\). Therefore one explicit initial value is
\[
               k_0=6\log2+24(14+|m|)+2J_\eta .
\tag{14}
\]
For all original local site sources with common radius \(\rho_\eta\),
\(J_\eta=12\rho_\eta\) is sufficient. A prescribed extra bounded
bosonic source family adds its actual extensive coefficient budget.
No physical massless inverse is used in (13)--(14).

## 4. The same mark has the local analytic complement estimate

At an admitted current input, write its complete physical density using
the actual positive gauge and stabilized Majorana references and its
complete interaction. The opposite quadratic potential introduced by
the reference change remains in that interaction, with its exact sign.
At depth zero the reference is the original Wilson operator and the
additional unmarked interaction is exactly \(V_0=0\).

The admitted bounds are on the unintegrated functions themselves:
the small complete GOOD analytic coefficient norm, the finite complete
global compact coefficient envelope, and the full original-source
map at its positive radius. They are not defined by the desired
integrated output. All even total Grassmann degrees are allowed,
including an odd fine degree with an odd external-source coefficient.

Choose these source radii once. For the complete original local site
family the already proved path-root bound is
\(2916e^{36a_{\rm Maj}}\rho_\eta\), where \(a_{\rm Maj}>0\)
is the actual source atom exponent. Thus the fixed choice
\[
 0<\rho_\eta\le
       \min\{1,N_\eta e^{-36a_{\rm Maj}}/2916\}
\tag{14a}
\]
meets any specified positive uniform source-map budget \(N_\eta\).
Use the actual guarded strong covariance constant \(\Lambda\) of
equation (12) in the
[uniform interacting compact component](../compact/uniform_interacting_compact_component.md).
Its complete fine polynomial radius is
\[
 h=1+\sqrt{2\Lambda}+\Lambda(432\sqrt3+1).
\tag{14b}
\]
The retained radius remains two. All later original-source polynomials
may be kept inside the complete interaction with these same original
mark weights; they are not assumed to become a new linear source map.
Admissibility of their local current-input norm is an actual input
condition. The unconditional contraction (8) preserves their original
weights even when that additional local condition has not been proved.

For precisely the actual reference and mixed input class in Sections 3
and 10 of the
[uniform interacting compact component](../compact/uniform_interacting_compact_component.md),
its equation (52) proves
\[
 \boxed{\displaystyle
 \|W_j(1)-W_j(0)\|_{\rm C11;\,\sigma/2,\,2,\,\rho,\,{\rm all\ sources}}
      \le\epsilon_{{\rm bad},j}
      \le K_{\rm bad}e^{-b_{\rm bad}/g_j^2},
                       \qquad0<g_j\le g_0.}
\tag{15}
\]
Here the constants are the explicit values from that component:
\[
 K_{\rm bad}=\frac{32\sigma A_f\epsilon_{\rm P}}{9u_0}
                \le\frac{4\sigma}{9},
 \qquad b_{\rm bad}=\frac{h_{\rm cut}r^2}{4\pi^2}>0.
\tag{15a}
\]
In (15a), \(h_{\rm cut}\) is the actual positive gauge cut gap denoted
\(h=c/13632\) in that component; it is distinguished from the fine
Grassmann radius \(h\) in (14b). The constants
\(\sigma,A_f,\epsilon_{\rm P},u_0,r\) are exactly its equations
(11), (13), (14), and (17), with the additional positive restrictions
of Section 10 imposed first. The positive \(g_0\) is the right-hand
side of its equation (45) with those final choices. Its equation
(55) fixes the global input cap including the exact opposite curvature
quadratic; equations (26) and (57) fix the positive original-source
radius and the final fine-angle and curvature domains. Every choice
is made before the depth and volume.

All relevant coarse charts are in the actual proved curvature domain.
The Gaussian target, support exponent and source radii are those of
the uniform component theorem, not reselected separately at each
depth. Thus (15) is the proved physical component bound, with its
complete interacting input conditions retained. The tagged-history
argument does not attempt to obtain that estimate from positivity
alone.

The common mark in (15) is the simultaneous specialization of the
independent cell marks in (2), multiplying each original BAD label.
The exact real
region partition is the same for the fixed chart chosen in Section 1.
The incoming physical density here is the actual one with earlier
history labels set to one. Thus (15) is the new-step marked partial
density of (9), evaluated at those earlier unit labels, on that
chosen chart. The normalized reference factor
\(\pi_{j+1}\), the reference contact Gaussian, and the other common
unmarked scalar factors cancel in this local logarithmic difference.
Consequently the local computation and (7) concern exactly the same
full integral. Only the local computation takes a logarithm, on the
domain where its complete zero-free estimate was proved.
Its estimate is uniform for every permitted choice of the frozen
coarse base. This does not identify the marked analytic functions
arising from two different base-centered partitions.

On the rest of the compact coarse domain use (7)--(10), with every
region coefficient still present. There is no assertion that the
local logarithm of (15) has a globally small extension. In particular
the marks can be set to one there with no boundary interpolation,
no omitted region, and no new scalar denominator.

## 5. Spatial roots and an explicit summable scale domain

The norm in (15) is the already fixed C11 norm on the current lattice.
It includes the complete connected support of each coefficient, every
coarse background argument, and every source endpoint. The actual
one-step conversion fills each coarse cell by all eighty-one fine
sites, reducing its support exponent by exactly eighty-one and
preserving the proved root budget as specified by the component
theorem. Its finite Gaussian collars are fixed independently of \(j\).

For comparing different depths, keep the same rescaled current-lattice
norm at each depth. If a current support \(Y\) is merely displayed
on the original lattice, it has at most \(81^j|Y|\) original sites,
and the identical support weight is
\[
                    e^{(\sigma/81^j)|{\rm filled}\ Y|}
                             \le e^{\sigma|Y|}.
\tag{16}
\]
Equality holds when the filled blocks are distinct before periodic
identifications.
For a specified original root, its ancestor cell is unique; there
is no new factor \(81^j\) in that root count. Equation (16) is a
display of the existing rescaling, not a claim of a fixed
original-mesh exponent. No local logarithm is transported through
an arbitrary coarse-BAD block in taking the following sum. At each
stage the estimate may be taken uniformly over its chosen permitted
chart; it is not a claim that differently marked charts glue.

Fix \(G\ge g_0^{-2}\) and \(\kappa>0\). For every admitted sequence
of current inputs whose parameters obey
\[
                              g_j^{-2}\ge G+\kappa j ,
\tag{17}
\]
equation (15) gives the exact current-lattice sum
\[
 \boxed{\displaystyle
 \sum_{j=0}^{J-1}
    \|W_j(1)-W_j(0)\|_{\rm C11}
 \le K_{\rm bad}e^{-b_{\rm bad}G}
       \frac{1-e^{-b_{\rm bad}\kappa J}}
                         {1-e^{-b_{\rm bad}\kappa}}.}
\tag{18}
\]
The tail from \(j=J\) is at most the same infinite geometric bound
multiplied by \(e^{-b_{\rm bad}\kappa J}\).
This sums complete norm bounds, not separate fixed Grassmann degrees.

The direction of the index in (17) is not a beta-function assertion.
For a finite physical blocking history, the ultraviolet-distance
index may instead be \(J-1-j\). If
\(g_{j,J}^{-2}\ge G+\kappa(J-1-j)\), the very same finite sum (18)
holds by reversing its indices. Thus the component arithmetic does
not prescribe an incorrect direction of physical running.

The global marked norm can be retained simultaneously. For instance,
choose the additional label radii by the explicit numbers
\[
 \delta_j=K_{\rm bad}e^{-b_{\rm bad}(G+\kappa j)},\qquad
                              w_j=e^{\delta_j}.
\tag{19}
\]
These are chosen label weights; they are not asserted global rare-event
probabilities. Equations (11) and (19) give exactly
\[
 \boxed{\displaystyle
 \frac{k_J}{81^J}
  \le k_0+
   K_{\rm bad}e^{-b_{\rm bad}G}
       \frac{1-(e^{-b_{\rm bad}\kappa}/81)^J}
                         {81-e^{-b_{\rm bad}\kappa}}.}
\tag{20}
\]
Alternatively use unit mark radii throughout, for which the added
term is zero. The complete global marked histories and the summable
local analytic bounds are thus simultaneously finite in the two
already declared joint-norm domains. No new contraction of a
coarse-chart norm has been inferred.

## 6. What this proves for scale accumulation

Equations (7)--(12) are identities and bounds for every actual finite
blocking history, without an interaction smallness assumption.
They retain the true nonproduct gauge reference, all physical
source coefficients and every global region label. The full
unweighted physical density has exactly its old extensive envelope.

Equations (15)--(18) apply the actual uniform complement theorem
where its concrete current-input hypotheses hold. For an exact
history satisfying those hypotheses, they are its complete local
complement estimates and their explicit summable scale majorant.
For independently admitted input problems they remain uniform
component estimates; they are not represented as a constructed
physical history.

This separation does not redefine the frozen joint norm. The global
statement is precisely the C10 exterior density norm with permitted
commuting marks; the local statement is precisely the C11 rooted
analytic coefficient norm at its existing rescaled lattice. Their
common marked integral identifies the coefficients being bounded.
A direct sum of the numerical bounds (18) records scale accumulation;
it is not an asserted renormalization of the full physical density.

The full physical uniform matching used in (15) is now supplied by
equations (45) and (52) and Section 10 of the
[uniform interacting compact component](../compact/uniform_interacting_compact_component.md),
including its non-Gaussian global input class, exact opposite reference
quadratic and complete scalar/source constants. Substituting (15a)
in (18)--(20) gives the actual admitted-input scale bounds. No abstract
product-measure contraction is used for the correlated reference.
Actual next-input membership, physical parameter tuning, and normalized
continuum source ratios remain respectively the distinct C15, C16, and
C18 obligations.
