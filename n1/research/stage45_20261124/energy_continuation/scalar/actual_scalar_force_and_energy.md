# Actual scalar compensation: a complete force bound and an intermediate energy bound

**25 November 2026 UTC. Human operator: Li Botao. AI author: GPT-6 Astra
Pro, scalar-energy agent. Parent: [Issue 72](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/72).
Route: Wilson–Majorana; bounded C15 continuation. Canonical input:
8316bf4e302d1e3c734f433907e174c983628666, tree
14cf174860b37f6849d2dcc1cd18ddabf35d5ee9. Local counterpart:
c56301912fa27a46d02b43a167ede249a7626f5d.**

## 1. Statement and the domain that is actually proved

This note proves actual estimates for the scalar compensation produced
by one integration with the canonical positive incoming reference.
The constants are uniform in its starting depth, compatible volume,
coupling \(0<g\le1/4\), and flat holonomy. The domain is a tube in
**all original link coordinates about a flat field**. It is not the
whole volume-independent small-plaquette domain.

The complete first derivative at the subsequent canonical stationary
mean is retained. Its entire exponential has separate coefficient
envelopes, one fixed weak matrix per original fine link, and a small
rooted activity bound at the moving radius. The remaining fine degrees
have an actual coefficient-energy bound on a fixed intermediate tube.
The subsequent
[pair-reserve proof](pair_reserve_centered_exponential.md) now bounds
their entire exponential on the same tube without a square-root atom
moment. The physically normalized rough joining and the full curved
extension remain separate requirements, as stated in Section 8.

The unchanged physical density is equation (5) of
[the exact next-input identity](../../../stage45_interface_20261124/background/exact_next_input_bounds.md).
Every determinant, full fine Pfaffian, remaining interacting coefficient,
original source contact and the exact scalar normalizer in that identity
remains. This note estimates its displayed classical scalar difference;
it does not replace the entire density by that difference.

The independent companion calculation
[actual_second_step_force.md](actual_second_step_force.md)
exhibits the first nonzero force of the actual first-output compensation
in a second step. Thus retaining the linear term is necessary even before
any source or mass estimate is considered.

## 2. A uniform complete budget for the actual difference

Use \(\mathcal M_S,s_0,b_0,B_C,\mathcal M_F,r_*,\rho_I\) exactly as
defined in
[the all-depth stationary-mean theorem](../../../stage40_connected_20261124/compact/all_depth_stationary_mean.md).
Take the definite allowed value
\[
 \rho_*=\min\left\{\frac{\rho_I}{2},
                  \frac{r_*}{96B_C\mathcal M_F}\right\},
 \qquad \rho_*\le s_0.
 \tag{1}
\]
All norms below use a common smaller positive support exponent from
[the complete reference-budget theorem](../../../stage40_connected_20261124/extraction/all_depth_reference_budget.md).
The support weights contain each original word, all winding paths, and
every substituted stationary-map support. Radius \(\rho_*\) is a radius
for all original coarse link coordinates, rather than for a selected
curvature or momentum family.

At zero kernel width let \(U_{*,j,0}\) denote the limit of the actual
stationary map, and use \(\mathcal S_{j,0}\) for the action with the
entire classical kernel \(4(a-q)\). The limit obeys the same uniform
coercivity and contraction estimates: it is the coefficientwise limit
of the exact normalized kernels on the declared common chart.
The physical scalar function considered first is
\[
 S_{j+1}^{+}(\bar U)
       -\mathcal S_{j,0}(U_{*,j,0}(\bar U);\bar U).
 \tag{2}
\]
No rescaling of a running coupling is made in (2). The separately
required difference
\((g^2/g_{j+1}^2-1)S_{j+1}^{+}\) must be retained if the next coupling
has another value.

The entire stationary value has fine-rooted norm at most
\(2\mathcal M_S\), including its constant coefficient. The exact
fine-to-coarse conversion used by the next-input theorem is 81.
The uncomposed positive reference on the current lattice has the
smaller bound \(\mathcal M_S\). Consequently (2) has the actual bound
\[
 \left\|S_{j+1}^{+}
       -\mathcal S_{j,0}(U_{*,j,0};\,\cdot)\right\|_{\rho_*,{\rm root}}
                         \le163\mathcal M_S.
 \tag{3}
\]
The surplus in \(\mathcal M_S\) already includes the kernel and filled
support conversions; no cancellation is needed for (3).

At every flat background the value and first derivative of (2) vanish.
Its full second derivative also vanishes. Indeed,
[positive_compact_reference.md](../../../stage40_20261124/reference/positive_compact_reference.md),
Section 3, proves that the incoming and outgoing reference Hessians are
the exact repeated free Hessians at every flat holonomy. The complete
quadratic kernel is
\(\lvert\bar u-B_3u\rvert^2/2\), by
[exact_normalization.md](../../../stage35_followup_20261124/kernel_normalization/exact_normalization.md),
equation (15). Minimizing the full positive interior quadratic form
therefore gives exactly the same outgoing Hessian. This is the complete
Schur-complement identity, with all aliases, noises, colors and winding
transports. No selected momentum test is substituted for it.

There is a precise supported use of this cancellation. Write (2) as
its absolutely convergent original supported action atoms. From each
atom subtract its constant, its complete first Taylor polynomial, and
its complete second Taylor polynomial in **the same independent link
coordinates about the chosen flat field**. The sum of all these
subtracted polynomials is exactly zero. Every remaining coefficient
has degree at least three; its original support is unchanged; its
complete absolute budget is no larger than (3). This is an exact
identity of the full action. It does not assert an atomwise Hessian
cancellation between unrelated graphs.

In particular this argument does not turn the twenty-one curvature
channels of
[full_word_curvature_and_difference.md](../../compact/full_word_curvature_and_difference.md)
into a local three-curvature expression. All their nonlinear terms
are still present. A coordinate tube about a flat connection is the
essential, stated domain restriction.

## 3. The finite-width normalized-kernel correction is at most 40

Retain the exact notation \(a=\sqrt{\det M}\) and \(q\) of the
normalized kernel. Its difference from \(4(a-q)\), divided by \(g^2\),
is exactly
\[
 -\frac32\log a
   +\log[1+\varepsilon(4a/g^2)]
   -\log[1+\varepsilon(4/g^2)].
 \tag{4}
\]
The entire function \(\varepsilon\) and the branch in (4) are those
of the exact normalization proof. At independent fine/coarse radii
\(2s_0\), the staircase word conversion uses relative-link radius
\(4s_0\). Equations (12) and (14) of that proof, with \(x=120s_0\),
give the complete coefficient bound
\[
 \left\|\frac{V_g-4(a-q)}{g^2}\right\|
 \le \left(\frac92+\frac{34g^2}{4}\right)(120s_0)^2
 \le\frac{161}{32}(120s_0)^2
 <6(120s_0)^2 .
 \tag{5}
\]
All terms in (5) begin in degree two at a flat field.

For completeness, interpolate the original kernel potentials by their
convex combination between \(V_g\) and \(4(a-q)\), keeping the original
gauge action. Both endpoint centered Hessians obey the same gap,
both kernel forces at the staircase vanish, and their complete action
budgets are bounded by the same \(\mathcal M_S\). Convexity of these
bounds gives the same stationary contraction for every interpolation
parameter. This constructs the whole interpolating stationary map
on (1), rather than assuming its existence.

Differentiate the stationary value with respect to the interpolation
parameter. Its fine derivative is zero, so its derivative is the exact
sum of the kernel differences evaluated at that stationary map.
Integrating the parameter gives the exact difference of the two
stationary values. The same marked composition as in the complete
reference budget costs at most two.

There are four kernel anchors per cell, the input filled-support
conversion is \(324e^{6561b_0}\), and the final coarse-root conversion
is 81. Thus
\[
 \left\|
 \frac{\mathcal S_{j,g}(U_{*,j,g};\,\cdot)
       -\mathcal S_{j,0}(U_{*,j,0};\,\cdot)}{g^2}
 \right\|_{\rho_*,{\rm root}}
 \le162\cdot324\cdot6(120s_0)^2e^{6561b_0}
 <40.
 \tag{6}
\]
The final strict inequality uses exactly
\[
 120s_0\le\frac1{128},\qquad
 e^{6561b_0}\le2,\qquad
 \frac{162\cdot324\cdot6\cdot2}{128^2}
                  =\frac{19683}{512}<40.
 \tag{7}
\]
The value and first derivative in (6) vanish at each flat field.
Its supported series can therefore be written, by the same exact
zero-polynomial identity, with all degrees at least two.
The finite-\(g\) quadratic term is retained. It is not asserted to
equal the zero-width Hessian.

## 4. Actual mean composition and all remote roots

Set
\[
                         \tau=\rho_*/64.
 \tag{8}
\]
Use two independent Pauli-coordinate slots on each original link:
one for its absolute displacement from the fixed flat field and one
for its right fine fluctuation. Both have component radius \(\tau\).
Their product lies in the original coordinate chart: the matrix
increment has norm at most \(e^{3\tau}-1\le4\tau\), and each coordinate
of its logarithm has coefficient norm at most
\[
       2[-\log(1-4\tau)]\le9\tau<\rho_*.
 \tag{9}
\]
Here \(\tau\le1/48\). These are full power-series inequalities for
the matrix exponential and logarithm. The two slot supports lie at
the same original edge, so the substitution does not enlarge a support.
The bounds \(163\mathcal M_S\) and 40 therefore also hold in these
independent slots. Their minimum total degrees remain respectively
three and two.

Now substitute the actual subsequent canonical stationary displacement,
with both its anchored and its complete rooted coordinate norm at most
\(r\le\tau/2\). This is an actual available map, not an arbitrary
function assumed small: Section 4 of the stationary-mean theorem and
the explicit absolute-map bounds in the compact component give it by
simultaneously reducing the real curvature and coarse radius. In the
present flat tube the real coarse center is flat. A further reduction
by the finite maximum of the two displayed absolute-map constants
makes both bounds at most any prescribed \(r>0\). A fixed unitary
change between left and right Pauli frames costs at most three in
their coordinate sums, which is included in that reduction.

The complete value of the compensation at this mean is retained as
its actual coarse-dependent scalar factor. Its divided-by-\(g^2\)
rooted budget is
\[
 \frac{652\mathcal M_S r^3}{g^2\tau^3}
                         +\frac{120r^2}{\tau^2}.
 \tag{10}
\]
The first contribution counts a root in the original support and a
root in one of the at least three mean legs: their bounds are 1 and
3. The second uses the corresponding counts 1 and 2 for the quadratic
finite-width correction. The inequalities
\(n2^{-(n-3)}\le3\) and \(n2^{-(n-2)}\le2\)
sum every possible marked leg. Constants are included.

For the complete right fine derivative at that mean, the coefficient
of fine degree one has mean degree at least two in (2), and at least
one in (6). Its full rooted norm is bounded by
\[
 \boxed{\displaystyle
       \lambda_{\rm root}(g,r)
       \le\frac{489\mathcal M_S r^2}{\tau^3}
                       +\frac{80g^2r}{\tau^2}.}
 \tag{11}
\]
For the first term, a root in the original support costs
\(163\mathcal M_S r^2/\tau^3\); a root in a substituted mean leg
costs at most twice that number. For the second term the two possible
root placements cost \(40g^2r/\tau^2\) each. This proves (11)
before summing different canonical coefficients or taking a supremum
over an integration variable. Every remote mean support is retained.

At the moving radius \(r=r_cg^{3/4}\), equations (10) and (11) become
the exact upper bounds
\[
 \frac{652\mathcal M_S r_c^3}{\tau^3}g^{1/4}
                    +\frac{120r_c^2}{\tau^2}g^{3/2},
 \tag{12}
\]
\[
 \lambda_{\rm root}(g,r_cg^{3/4})
 \le\frac{489\mathcal M_S r_c^2}{\tau^3}g^{3/2}
                       +\frac{80r_c}{\tau^2}g^{11/4}.
 \tag{13}
\]

## 5. The complete linear exponential, coefficient by coefficient

Group the full degree-one term by its actual fine link, keeping all
three coordinates and all coarse coefficient/support labels. Each
original link is selected at most once in the product of these
exponentials. Its integrated footprint is that one link. Its remote
declared supports are those of its actual mean-composed coefficients.

Give each link a fixed additional reserve
\[
 \kappa=\min\left\{\frac{\delta_0}{512p},
                          \frac{h}{1024\pi^2}\right\}>0,
 \tag{14}
\]
where \(p,\delta_0,h\) are the already fixed compact-component
constants. The weak matrix is \(2\kappa I\) on the link's three real
coordinates. All selected links together satisfy
\(p\sum W_e\le\delta_0 I/256\), independently of their remote
coarse supports. This is a strict extra reserve.

Write \(\lambda_e\) for the sum of the separate weighted coefficient
envelopes of that link's linear form; it is bounded by (11).
For each ordered list of \(k\ge1\) coefficients in its exponential,
put \(x=|v_e|^2/g^2\). The elementary inequality
\[
 \frac{x^{k/2}}{k!}
 \le\kappa^{-k/2}\exp(\sqrt{\kappa x})
 \le\kappa^{-k/2}\exp(\kappa x+1/4)
 \tag{15}
\]
gives a separate envelope for that list, with coefficient weight
\[
 e^{1/4}\prod_{\ell=1}^{k}
            \frac{\lambda_{e,\zeta_\ell,Y_\ell}}{g\sqrt\kappa}
 \quad\hbox{and common Gaussian factor}\quad
          e^{\kappa|v_e|^2/g^2}.
 \tag{16}
\]
This proves coefficientwise control of every odd and even order.
It does not infer coefficient bounds from a pointwise completed square.
If \(\sup_e\lambda_e/(g\sqrt\kappa)\le1/2\), the same ordered-list
and marked-root summation as in
[coefficient_energy_exponential.md](../../../stage40_connected_20261124/compact/coefficient_energy_exponential.md)
gives
\[
 \boxed{\displaystyle
 b_{{\rm linear},{\rm root}}
 \le
 \frac{e^{1/4}\lambda_{\rm root}}
      {g\sqrt\kappa
       (1-\sup_e\lambda_e/(g\sqrt\kappa))^2}
 \le\frac{4e^{1/4}\lambda_{\rm root}}{g\sqrt\kappa}.}
 \tag{17}
\]
The additional weak trace charge is at most
\(\exp(6\kappa/\delta_0)\) per selected link.
Equations (13) and (17) are therefore a genuine small complete
linear-activity estimate, with powers \(g^{1/2}\) and \(g^{7/4}\).
If this fine-rooted norm is reported in next-coarse units, the explicit
conversion factor is again 81.

For any desired fine-rooted charged bound \(\varepsilon>0\), it suffices
to impose the following entirely explicit additional coupling restriction:
\[
 \sqrt g\left(
       \frac{489\mathcal M_S r_c^2}{\tau^3}
       +\frac{80r_c}{\tau^2}\right)
 \le\sqrt\kappa\,
       \min\left\{\frac12,
          \frac{\varepsilon}{4e^{1/4+6\kappa/\delta_0}}\right\}.
 \tag{18}
\]
The restriction uses \(g\le1\), so the term with \(g^{7/4}\) is
also bounded by the displayed \(g^{1/2}\).

For comparison, the completed-square estimate has a different scope:
\[
 \frac{|L(v)|}{g^2}
 \le\frac{\kappa|v|^2}{g^2}
                          +\frac{|L|_{\rm coefficient}^2}{4\kappa g^2}.
 \tag{19}
\]
Its supported products join at their actual derivative link. Counting
both root placements gives a rooted constant envelope no larger than
\(\lambda_{\rm root}^2/(2\kappa g^2)\).
Equation (13) makes that bound a sum of terms with powers
\(g,g^{9/4},g^{7/2}\). It is not itself the activity norm (17).
No exact physical scalar factor or linear interaction has been dropped.

## 6. Actual intermediate-field coefficient energy

Retain the entire remainder after the value and degree-one term in
the right fine slot. Require \(r\le r_{\rm fixed}\le\tau/2\) and
\(|v_e|\le r_{\rm fixed}\) for every fine coordinate in its support.
Every monomial now has at least two fine factors.

Reserve its first two fine factors in a fixed ordering and use
\[
 |v_{e,a}v_{f,b}|
                  \le\frac{|v_e|^2+|v_f|^2}{2}.
 \tag{20}
\]
All its remaining fine factors stay in the exact coefficient and
are bounded by \(r_{\rm fixed}\). Original and substituted supports
are unchanged. For (2), at least one additional mean or fine factor
is present. For (6), a quadratic term can be present. The marked-root
count consequently gives the actual complete energy budget
\[
 \boxed{\displaystyle
 \lambda_{{\rm centered},{\rm root}}
 \le\frac{163\mathcal M_S(2r+r_{\rm fixed})}{\tau^3}
                         +\frac{60g^2}{\tau^2}.}
 \tag{21}
\]
One root in a mean factor accounts for the second \(r\) in the first
term. In the second term its original-support budget is \(40/\tau^2\);
the marked mean contribution is at most
\(40r/\tau^3\le20/\tau^2\).

For example the fixed choices
\[
 0<r_c\le r_{\rm fixed}
 \le\min\left\{\frac\tau2,
                    \frac{\kappa\tau^3}{978\mathcal M_S}\right\},
 \qquad
 g^2\le\frac{\kappa\tau^2}{120}
 \tag{22}
\]
give \(\lambda_{{\rm centered},{\rm root}}\le\kappa\), also at
\(r=r_cg^{3/4}\). Thus the intermediate-field coefficient envelope
uses a fixed strict part of the positive quadratic reserve. It has
no \(g^{-2}\) global-cap loss. This is an actual bound for the
one-step compensation on its stated coordinate tube.

## 7. What the two thresholds now do and do not control

The small threshold \(r_cg^{3/4}\) makes (12) and the full linear
activity (17) small. Between that threshold and \(r_{\rm fixed}\),
(21) gives the complete centered coefficient-energy input.
Every fixed fine configuration outside this intermediate tube is still
part of the original compact integral; it is not estimated by (21).

All results above concern the canonical one-step scalar output.
At the first step this is the actual physical classical output.
At a later starting depth the incoming canonical positive reference
is specified, and its own exact scalar output is bounded. These
statements do not assert that every prior physical interaction has
already become another admitted canonical input.

The flat tube also does not exhaust the admitted small-curvature
domain uniformly in volume. In particular a small bound on every
plaquette does not place every full link configuration in one fixed
flat-coordinate tube. No curvature localization, orientation-odd
cancellation, topology deletion, or winding deletion is used to
bridge this gap.

## 8. Pair-reserve continuation and the first remaining scalar requirement

The weak-energy theorem for the existing positive reference uses the
specific finite moment
\[
 \sup_x\sum_{i:\,x\in Y_i}
 e^{2a|Y_i|}\sqrt{M_i}(D_i+1)<\infty,
 \tag{23}
\]
where \(M_i\) is a complete analytic atom budget and \(D_i\) counts
its original integrated fine coordinates. See Section 3 of
[weak_energy_trace_and_fixed_angle.md](../../../stage40_connected_20261124/compact/weak_energy_trace_and_fixed_angle.md).
That theorem explicitly does not infer (23) by taking square roots
of an arbitrary Banach-series norm.

For the generated centered compensation, (3) and (21) provide the
ordinary complete rooted budget. They do not prove (23) for its
actual induced atom decomposition. The subsequent
[pair-reserve proof](pair_reserve_centered_exponential.md) supplies an
alternative: assign every full fine Taylor monomial to its two
reserved original fine-link factors and give their pair one fixed
exponentially summable reserve. Each actual ordered coefficient list
keeps its whole fine-variable footprint and every remote support.
Only its weak matrix has rank at most six. Pair tags are selected
once, and the Gaussian forest differentiates its density rather than
the bounded extension indicators. The resulting complete centered
primitive is bounded by the ordinary rooted energy input at a larger
support exponent, with no use or assertion of (23).

Consequently the scalar value, whole linear exponential and whole
centered exponential have actual budgets on this flat intermediate
tube. The first remaining steps are the intrinsic curved-background
extension at the full declared supports and the normalized rough-region
comparison joined to the full physical source hierarchy. The broader
energy/rough joining is concurrent work under Issue 91.

**Status:** proved bounded one-step flat-tube estimates, with complete
linear and centered primitives in the stated companion proofs;
the full two-threshold output theorem remains open.
No change to the frozen criteria or score 40 is requested.
