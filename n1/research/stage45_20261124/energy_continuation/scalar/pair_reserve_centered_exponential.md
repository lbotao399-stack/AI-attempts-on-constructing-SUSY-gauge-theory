# The complete centered exponential with one quadratic reserve per fine-link pair

**25 November 2026 UTC. Human operator: Li Botao. Pair-allocation proposal:
GPT-6 Astra Pro, coordinating agent. Derivation and Gaussian-interface check:
GPT-6 Astra Pro, scalar-energy agent. Parent Issue 72; Wilson–Majorana,
bounded C15 continuation. Canonical input:
8316bf4e302d1e3c734f433907e174c983628666.**

## 1. Actual input and claim

The actual centered scalar compensation in
[actual_scalar_force_and_energy.md](actual_scalar_force_and_energy.md)
has its whole value and whole fine-linear term retained separately.
Its remaining fine Taylor monomials have degree at least two. The
actual complete rooted energy budget, including all stationary-map
coefficients, is
\[
 \lambda_{{\rm centered},{\rm root}}
 \le\frac{163\mathcal M_S(2r+r_{\rm fixed})}{\tau^3}
                              +\frac{60g^2}{\tau^2},
 \qquad
 0<r\le r_{\rm fixed}\le\tau/2.
 \tag{1}
\]
Here the radii, \(\mathcal M_S,\tau\), finite-width normalization and
actual mean are exactly those already established in that note.
The domain remains the full original-link coordinate tube about an
arbitrary flat background, with all flat holonomies. Every fine
variable in the intermediate tube obeys \(|v_e|\le r_{\rm fixed}\).

This note proves a complete, coefficientwise exponential estimate
from (1), using the ordinary rooted norm at a larger support exponent.
It needs no square-root moment of the generated atoms.
It also checks the full fine-variable support and the measurable
Gaussian forest hypotheses. The two pair endpoints are only the
support of its weak matrix; they are not the whole integration
footprint of its activity.

Use a fixed positive support exponent \(a\) such that the preceding
actual scalar budget holds at \(4a\). Shrinking an already proved
support exponent preserves (1). The target activity exponent here
is \(2a\). In the notation of the compact-component assembly, its
existing input margin \(1024a\) permits the same construction with
pair decay exponent \(128a\), energy input exponent \(512a\), and
primitive output exponent \(256a\). Thus the exponent loss below
fits the existing overlap and Gaussian machinery.

## 2. An exact pair grouping with all functional supports

Expand the centered scalar in all its original fine Taylor variables
and its complete canonical coarse coefficients. Keep every original
connected support and every substituted mean support as an atom label.
Choose a fixed ordering of the original fine coordinates. In each
monomial reserve its first two fine occurrences and assign the
monomial to their unordered link pair \(\{e,f\}\). Repetition
\(e=f\) is allowed. All other fine factors remain in that monomial.
Every monomial is assigned exactly once.

The elementary inequality
\[
       |v_e|\,|v_f|
                    \le\frac{|v_e|^2+|v_f|^2}{2}
 \tag{2}
\]
is valid for the reserved factors, including two different coordinates
of the same link. Bounding only the other fine factors by their
already proved intermediate radius gives separate nonnegative envelopes
\[
 |Q_{\{e,f\},\zeta,Y}(v)|
       \le\lambda_{\{e,f\},\zeta,Y}
                                   (|v_e|^2+|v_f|^2).
 \tag{3}
\]
The label in (3) also retains the original fine monomial when necessary.
Its full connected support \(Y\) contains both pair anchors and every
other fine variable and coarse argument. With the original coefficient
radius weights, the sum of these envelopes at exponent \(4a\) is bounded
by exactly (1). Splitting into pairs does not increase that sum: it
is a partition of the same monomials used in the proof of (1).

At fixed finite volume there are finitely many fine links and hence
finitely many unordered pairs. Absolute convergence on the intermediate
tube gives the exact scalar identity
\[
 \exp\left[\frac1{g^2}\sum_{\{e,f\}}Q_{\{e,f\}}\right]
   =\prod_{\{e,f\}}\left[
            1+\left(e^{Q_{\{e,f\}}/g^2}-1\right)\right].
 \tag{4}
\]
The sign of the scalar compensation is its exact sign in the density;
the estimates below cover either sign. Each pair label is selected
at most once in (4).

For clarity, a factor \(Q_{\{e,f\}}\) can contain terms with arbitrarily
remote fine and coarse supports. It is not declared to be a local
function of the pair alone. Expand its exponential into ordered lists
of its actual supported coefficient atoms **before** overlap grouping.
Every such list has a finite actual fine-variable footprint and the
connected union of its entire declared supports. These unions are
connected because all atoms in the list contain the same pair.
No union of all possible remote supports is assigned to one activity.

## 3. Exact measurable extensions on the auxiliary Gaussian space

Before expanding the original intermediate-domain indicators, multiply
each fine monomial in (3) by the indicator that every variable in its
actual fine footprint lies in its intermediate ball. Use that same
indicator for every coarse coefficient of this monomial. It introduces
no variable outside that footprint.

On the original intermediate domain every such indicator is one.
Thus the resulting pair grouping still agrees exactly with the physical
integrand there, coefficient by coefficient. Its values elsewhere are
only a measurable extension for the auxiliary Gaussian coordinates.
The exact construction in
[auxiliary_gaussian_extensions.md](../../../stage40_connected_20261124/compact/auxiliary_gaussian_extensions.md)
applies: expand the same original indicator product with the same
extensions in every term. Outside its domain the expanded terms cancel
pointwise. No additional physical exclusion or rare-event label is
introduced by these extension indicators.

Each extended atom obeys (3) on the entire auxiliary Gaussian space:
the bound holds on its intermediate domain and the atom is zero
elsewhere. An ordered list has the union of the original fine
footprints and the product of these indicators. Its additional
fine variables are still integrated and still participate in
overlap and Gaussian covariance connections.

This statement concerns the intermediate contribution only. It does
not define or bound the original scalar compensation on a physically
rough configuration outside the flat intermediate tube.

## 4. Uniform pair reserves with all pair incidences

Let \(\operatorname{dist}(e,f)\) be the periodic lattice distance
between the pair's working-cell anchors. A declared support containing
them is connected, so
\[
                        \operatorname{dist}(e,f)\le |Y|.
 \tag{5}
\]
Full winding words remain in \(Y\); only the auxiliary numerical
reserve uses this distance. A working cell has at most 244 original
nonforest links. This conservative bound also covers a fine-vertex
description, which has at most four outgoing links.

Retain the geometric sum already used in the compact proof,
\[
             S_a=\left(\frac{1+e^{-a}}{1-e^{-a}}\right)^4 .
 \tag{6}
\]
For any compatible periodic volume, choose one minimum-distance
representative of each cell displacement in the integer cover.
Their sum is bounded by the full infinite-lattice sum (6).
Consequently, for each actual link,
\[
                 \sum_f e^{-a\operatorname{dist}(e,f)}
                                      \le244S_a .
 \tag{7}
\]
This includes all small-period multiplicities of actual links.

Choose the following fixed constants, before the coupling and volume:
\[
 \kappa_0=\min\left\{
       \frac{\delta_0}{4096pS_a},
       \frac{h}{8192\pi^2S_a}\right\},
 \qquad
 \kappa_{\{e,f\}}=\kappa_0
                    e^{-a\operatorname{dist}(e,f)}.
 \tag{8}
\]
Here \(p,\delta_0,h\) are the exact already fixed compact-component
constants. The weak matrix for one selected pair is
\[
 W_{\{e,f\}}=2\kappa_{\{e,f\}}(I_e+I_f).
 \tag{9}
\]
The identities in (9) act on the original three real coordinates of
the indicated links and are zero on the other coordinates. This is
only an envelope matrix, not a modification of the physical Hessian.
For \(e=f\), both occurrences in (9) are retained.
In either case its rank is at most six and
\[
                    \operatorname{Tr}W_{\{e,f\}}
                              =12\kappa_{\{e,f\}}.
 \tag{10}
\]

A fixed coordinate block \(e\) receives \(2\kappa_{\{e,f\}}\)
from each distinct pair and \(4\kappa_{\{e,e\}}\) from its self-pair.
Since each pair is selected at most once, (7) proves
\[
 \begin{split}
 p\sum_{\{e,f\}\ {\rm selected}}W_{\{e,f\}}
 &\le 2p\kappa_0(244S_a+1)I\\
 &\le\frac{245}{2048}\delta_0 I
                                      <\frac{\delta_0}{8}I .
 \end{split}
 \tag{11}
\]
The scalar exponential growth on the compact coordinates is at most
\[
 \frac{245\kappa_0S_a}{g^2}\sum_e|v_e|^2
 \le\frac{245h}{8192\pi^2g^2}\sum_e|v_e|^2
                  <\frac{h}{32\pi^2g^2}\sum_e|v_e|^2 .
 \tag{12}
\]
These are simultaneous bounds on all selected pairs, without a
disjointness assumption between pairs inside one joined activity.

For comparison with the existing budgets, the old two weak families
use at most \(\delta_0/16\), and the separately proved link-linear
family uses at most \(\delta_0/256\). Together with (11), their total
is at most
\[
            \frac{128+8+245}{2048}\delta_0 I
             =\frac{381}{2048}\delta_0 I
                                      <\frac{\delta_0}{2}I .
 \tag{13}
\]
The analogous compact coefficient sum is at most
\[
                  \frac{381h}{8192\pi^2}
                                           <\frac{h}{16\pi^2}.
 \tag{14}
\]
In (14), the old two families cost \(h/(64\pi^2)\), the linear
family costs at most \(h/(1024\pi^2)\), and (12) supplies the
pair contribution. All reserves therefore remain strict.

For joint use with the centered original-current family in equation (17)
of
[curved_stationary_source_transport.md](../step/curved_stationary_source_transport.md),
first use the **same** \(h,\delta_0,p\) in both reserve selections.
That source note initially displays first-step constants; its matrices
must not be added numerically to a different all-depth reserve without
this common choice. Reducing its \(\kappa_S\) according to the same
displayed minimum, and using the common Hölder pair in its rank charge
and source-radius restriction, preserves its proved incidence argument.
The additional source family then costs at most
\(\delta_0/2048\) in the precision and \(h/(128\pi^2)\) in compact
energy. The full simultaneous totals are
\[
 p\sum W_i\le\frac{382}{2048}\delta_0 I
                                      <\frac{\delta_0}{2}I,
 \qquad
 \text{compact energy coefficient}
       \le\frac{445h}{8192\pi^2}
                                      <\frac{h}{16\pi^2}.
 \tag{14a}
\]
This supplies the simultaneous allocation when both actual inputs
occur in the same integral. It does not assert that the first-step
current theorem has already proved the later physical source dictionary
or its stationary source-radius condition.

## 5. Separate exponential coefficient envelopes and rooted sums

For a fixed pair expand the entire exponential, retaining ordered
coefficient lists:
\[
 e^{Q_{\{e,f\}}/g^2}-1
   =\sum_{k\ge1}\frac1{k!}
       \prod_{\ell=1}^{k}
             \left(\sum_{\zeta,Y}
                     Q_{\{e,f\},\zeta,Y}/g^2\right).
 \tag{15}
\]
Put \(x=(|v_e|^2+|v_f|^2)/g^2\). The positive exponential series
gives for every \(k\ge1\)
\[
               \frac{x^k}{k!}
                 \le\kappa_{\{e,f\}}^{-k}
                                     e^{\kappa_{\{e,f\}}x}.
 \tag{16}
\]
Thus each ordered list in (15), before any integration or coefficient
sum, has envelope
\[
 \left[\prod_{\ell=1}^{k}
       \frac{\lambda_{\{e,f\},\zeta_\ell,Y_\ell}}
            {\kappa_{\{e,f\}}}\right]
            \exp\left(\frac12\phi^TW_{\{e,f\}}\phi\right),
 \qquad v=g\phi .
 \tag{17}
\]
Every other fine variable is still an argument of that coefficient
function and belongs to its integration footprint. Its magnitude
has been bounded through the intermediate extension, not removed.

Dividing one original coefficient by its pair reserve costs
\(\kappa_0^{-1}e^{a\operatorname{dist}(e,f)}\).
Equation (5) pays it from that coefficient's support weight:
\[
 e^{2a|Y|}
 \frac{\lambda_{\{e,f\},\zeta,Y}}{\kappa_{\{e,f\}}}
 \le\kappa_0^{-1}
                e^{3a|Y|}\lambda_{\{e,f\},\zeta,Y}.
 \tag{18}
\]
Every coefficient in a list contains the pair, so (18) pays every
one of its \(k\) divisions separately. Support-union weights and
the original radius weights are submultiplicative.

Let the left side of (1), evaluated at exponent \(4a\), be at most
\(\kappa_0/2\). At each pair the rescaled sum of its coefficient
envelopes at exponent \(2a\) is then at most one half: fixing
either pair endpoint bounds that sum by the ordinary rooted input.
For a root in a union of \(k\) original supports, mark its containing
factor and sum all \(k\) possible placements. The exact series
\(\sum_{k\ge1}k(1/2)^{k-1}=4\), together with (18), gives
\[
 \boxed{\displaystyle
 \left\|e^{Q/g^2}-1\right\|_{{\rm pair\ primitives},\,2a}
               \le\frac{4\lambda_{{\rm centered},{\rm root},\,4a}}
                            {\kappa_0}.}
 \tag{19}
\]
The notation in (19) means the complete sum of primitive Mayer
corrections from the exact pair product (4), with their ordered
coefficient/support lists. It is not the norm of one whole-volume
Mayer correction.

The weak trace theorem applies to the entire selected sum (11).
By (10), its extra charge for a primitive pair is at most
\(\exp(12\kappa_0/\delta_0)\). Therefore the charged primitive bound is
\[
 \boxed{\displaystyle
 \epsilon_{\rm pair}
 \le\frac{4e^{12\kappa_0/\delta_0}}{\kappa_0}
           \lambda_{{\rm centered},{\rm root},\,4a}.}
 \tag{20}
\]
No determinant rank proportional to the other fine variables or
remote coarse arguments has been assigned to (9).
Their full coordinate and support counts remain available to the
finite-collar covariance proof.

## 6. Explicit actual choices and the moving threshold

For any desired charged primitive budget \(\varepsilon>0\), define
only the dimensionless allocation
\[
 \mu=\min\left\{\frac12,
          \frac{\varepsilon}{4e^{12\kappa_0/\delta_0}}\right\}.
 \tag{21}
\]
Take
\[
 \begin{split}
 0<r_c\le r_{\rm fixed}
 &\le\min\left\{\frac\tau2,
          \frac{\kappa_0\mu\tau^3}{978\mathcal M_S}\right\},\\
 g^2&\le\min\left\{\frac1{16},
                         \frac{\kappa_0\mu\tau^2}{120}\right\},
 \qquad r=r_cg^{3/4}.
 \end{split}
 \tag{22}
\]
The first term in (1) is then at most \(\kappa_0\mu/2\);
the second is at most \(\kappa_0\mu/2\).
Equations (19)–(22) prove
\[
                            \epsilon_{\rm pair}\le\varepsilon .
 \tag{23}
\]
All constants in (22) were fixed before the starting depth and volume.
The scalar value and complete linear primitive are already bounded
by equations (12)–(18) of the preceding scalar note. Tightening its
explicit coupling bound simultaneously with (22) makes the entire
scalar compensation fit any chosen allocation of those three
primitive budgets on this flat intermediate tube.

For an input reported in next-coarse rather than current fine-rooted
units, retain the original factor 81 in the chosen budget
\(\varepsilon\). The preceding physical source factors and
Majorana field have not been incorporated into or removed from
these scalar estimates.

## 7. Compatibility with the actual Gaussian and Majorana forests

The required functional hypotheses are those of
[stable_gaussian_tensor_forests.md](../../../stage40_connected_20261124/quartic/stable_gaussian_tensor_forests.md)
and
[gaussian_activity_convergence.md](../../../stage40_connected_20261124/quartic/gaussian_activity_convergence.md),
with the all-depth finite-collar constants of
[all_depth_finite_covariance_core.md](../../../stage40_connected_20261124/quartic/all_depth_finite_covariance_core.md).
They hold here as follows.

1. **Full integration footprints.** A primitive is an actual ordered
   coefficient list from (15). Its integration footprint is the union
   of every original fine variable appearing in that list and in its
   fixed extension indicators. It can be much larger than the two
   reserved links. Its declared support contains that entire footprint,
   all stationary coarse arguments and every original path.
2. **Exact original tags.** Equation (4) permits at most one primitive
   list from a given pair. The original pair tag is retained through
   both overlap groupings and through the fermion forest. Two lists
   carrying the same pair necessarily share the pair anchors, so
   their incompatibility has a declared geometric overlap. The
   positive majorant may ignore this restriction when summing weights;
   the exact integral and the simultaneous matrices do not.
3. **Measurable activities.** The extended coefficient functions have
   the separate envelopes (17) on the whole auxiliary Gaussian space.
   The forest theorem convolves them in all their actual variables.
   Its Hermite identity places every derivative on the independent
   Gaussian density; it does not differentiate the extension indicators
   or demand derivative bounds on the other fine factors in (3).
4. **Positive matrices.** The Gaussian theorem only requires a positive
   semidefinite envelope matrix supported inside the activity's full
   integration footprint. It does not require that matrix to be
   nonzero on every such coordinate. Equation (9) therefore has the
   correct rank and support. Equations (11)–(14) supply its simultaneous
   reserve together with the old weak families.
5. **Full overlap grouping.** Group by complete declared supports as
   in Section 8 of
   [uniform_interacting_compact_component.md](../../../stage40_connected_20261124/compact/uniform_interacting_compact_component.md).
   Compatible grouped activities have disjoint actual integration
   footprints. Every component retains the sum of the original pair
   matrices, counted once per pair. The Gaussian convolution and
   independent forest Haar integrals therefore factor in exactly the
   manner required by that theorem. All scalar pair primitives have
   fine Majorana degree zero and may enter the unchanged full
   Majorana forest with all other fields and sources retained.

In particular the derivative step does not force a reserve on every
remote fine variable. Its full coordinate factorials and its
finite-collar density factors are paid by the existing support
budgets. No physical support is replaced by an energy-matrix support.

## 8. Outcome and first remaining gap

The entire centered scalar exponential is now controlled on the
already proved flat intermediate tube. The moment
\(\sum_i e^{2a|Y_i|}\sqrt{M_i}(D_i+1)\) was not established and is
not used: a fixed, summable pair allocation supplies the required
alternative. The complete value, linear exponential and centered
exponential all have actual explicit budgets for one canonical-input
step, with the exact finite-width normalization retained. These are
the displayed classical difference at the same reference coupling,
as fixed in Section 2 of the preceding note. If a next coupling is
changed, its exact additional term
\((g^2/g_{j+1}^2-1)S_{j+1}^{+}\) still requires its own admitted
coefficient bound. The Gaussian determinant, full Pfaffian and other
interacting/source coefficients stay in the original density.

The first remaining scalar requirement is the extension from these
flat coordinate tubes to the full intrinsic small-curvature domain,
together with the actual physically normalized rough joining outside
the fixed intermediate threshold. The separately reviewed
[global-minimum chart theorem](../step/global_minimum_stationary_chart.md)
does identify the global variational minimum with the local analytic
stationary branch on its explicitly bounded **total-action** domain.
For fixed terminal volume that includes a neighborhood of every flat
holonomy. It is not yet the full volume-uniform intrinsic
small-plaquette statement, and does not supply the physically
normalized connected rough coefficient expansion.

No all-depth interacting physical closure, signed critical-source
matching, mass trajectory or C15 completion is claimed. The frozen
score remains 40.
