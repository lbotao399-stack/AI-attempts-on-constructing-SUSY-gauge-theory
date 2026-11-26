# Complete classical energy atoms in the compact component

**24 November 2026, America/Los_Angeles. Human operator: Li Botao.
AI author: ChatGPT GPT-6 Astra Pro, coordinating agent.**
Task stage45-energy-rough-20261124, [Issue 91](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/91),
bounded child of Issue 72. Input
8316bf4e302d1e3c734f433907e174c983628666.
Route: Wilson--Majorana. The original B08/C14/C15 criteria are unchanged.

## 1. Result and exact scope

The complete compact component admits a class of classical scalar
interactions divided by \(g^2\) whose compact supremum is not bounded
as \(g\) decreases. The additional hypothesis is a summable **separate
coefficient and support energy envelope**, with an explicit small
square-root moment. The conclusion retains the original Gaussian,
positive cuts, compact normalization, complete Majorana/source
polynomial and all field configurations.

For this class, the large global supremum is not charged as a
fixed scalar \(B_2/g^2\) at every bad cell. Its actual energy is paid
from the positive compact and Gaussian reserves. This works also
with the moving fine radius \(r(g)=r_cg^{3/4}\).

This is an extension of a component theorem to a verified class of
inputs. Membership of the complete **generated** classical remainder
is a separate mathematical question. Section 7 provides an explicit
full-word energy calculation; it does not infer the required global
moment after an unproved stationary composition. No milestone credit
is requested by this note.

The precise inherited inputs are:

- [uniform interacting compact component](../../stage40_connected_20261124/compact/uniform_interacting_compact_component.md);
- [individual coefficient-energy exponential](../../stage40_connected_20261124/compact/coefficient_energy_exponential.md);
- [simultaneous weak trace charges](../../stage40_connected_20261124/compact/weak_energy_trace_and_fixed_angle.md);
- [exact compact rough identity](../../stage40_connected_20261124/compact/exact_gaussian_rough_identity.md);
- [moving-radius component](../../stage45_20261124/compact/coupling_dependent_good_radius.md).

Their original notation \(h,p,\delta_0,a,\epsilon_{\rm P}\), coefficient
weights, physical normalization and Gaussian support convention are
used below. The new energy family is scalar in the fine and external
Grassmann variables; all Grassmann dependence in the existing input
remains present.

## 2. Complete energy-family hypotheses

Use the same source's \(i,W_i,Y_i,D_i,\lambda_i,\kappa_i\) notation
for an additional family. \(W_i\) is the actual fine-link integration
footprint, \(D_i=3|W_i|\) its real coordinate count, and \(Y_i\) the
complete connected support. In particular \(Y_i\) contains every
coarse, stationary-mean and guard support. It is not replaced by
\(W_i\).

Each \(R_i\) is an actual scalar function before fine integration,
with its full coarse Taylor expansion. Let \(|R_i(v)|_{\rm env}\)
mean a sum of **separate** nonnegative envelopes of those canonical
coefficients, at the stated coarse radii. Require, on the entire
original compact principal domain and on the actual guarded
coefficient contours,
\[
 |R_i(v)|_{\rm env}\le
             \lambda_i\sum_{e\in W_i}|v_e|^2,
 \qquad \lambda_i\ge0.                                      \tag{1}
\]
The unweighted coefficient envelopes must exist separately before
they are summed in (1). Fine coefficients are bounded as functions
of their real variables; no derivative of a hard indicator is taken.

Atoms with different coefficient supports can be separated into
different scalar summands. Equivalently one may use the original
ordered coefficient/support lists and their marked-root bound.
Every resulting physical exponential is selected once in its
Mayer product. In particular, internal powers of the same
exponential do not spend its quadratic reserve repeatedly.

Apply the source's square-root moment to this new family:
\[
 \mathcal M=
 \sup_x\sum_{i:x\in Y_i}
       e^{1024a|Y_i|}(D_i+1)\sqrt{\lambda_i}.                 \tag{2}
\]
The exponent 1024a retains the support reserve of the complete
component. A merely summable norm of the \(\lambda_i\) is not (2).
Zero-envelope atoms vanish and need no reserve.

Choose, before \(g\),
\[
 \kappa_0=\min\left\{1,\frac{\delta_0}{64p},
                            \frac{h}{64\pi^2}\right\},
 \qquad
 \kappa_i=\frac{\kappa_0\sqrt{\lambda_i}}{D_i+1},              \tag{3}
\]
and require
\[
 \boxed{\quad
 \mathcal M\le
 \min\left\{1,\frac{\kappa_0}{2},
                  \frac{\kappa_0\epsilon_{\rm P}}{8e^{1/8}}
       \right\}.
 \quad}                                                     \tag{4}
\]
All original ordinary input conditions are retained for the
remaining interaction. The new complete input is exactly the old
one multiplied by
\[
                       \exp\left[-\sum_iR_i/g^2\right].      \tag{5}
\]
Neither a scalar coefficient nor a field is omitted from (5).

For auxiliary Gaussian integration, extend each new physical Mayer
correction by zero outside the original principal balls of its full
actual integration footprint. Use the same fixed indicator for every
coefficient, as in the inherited
[auxiliary Gaussian extensions](../../stage40_connected_20261124/compact/auxiliary_gaussian_extensions.md).
This agrees with the original unexpanded compact integral and preserves
the separate envelope (1). The extension, rather than the original
principal-angle formula outside its domain, is what is smoothed by the
Gaussian convolution. No derivative of that indicator is taken.

## 3. Individual ordered coefficients and every rough subset

Expand the complete scalar factor
\[
 e^{-R_i/g^2}-1
     =\sum_{k\ge1}\frac{(-1)^k}{k!}
                         (R_i/g^2)^k.                       \tag{6}
\]
For each individual ordered list of its coefficient/support
atoms, the source's elementary exponential estimate gives an
envelope equal to its product of coefficient envelopes times
\(\kappa_i^{-k}\), multiplied by
\[
             \exp\left[
                \frac{\kappa_i}{g^2}
                     \sum_{e\in W_i}|v_e|^2\right].          \tag{7}
\]
This estimate precedes all coefficient summation and integration.

Let \(D\) be any actual set of bad cells, and let \(G\) be its
complement. Intersect the fine-link footprints with those sets
using the original incidence convention. Since \(v_G=g\phi_G\),
(7) splits **exactly** into
\[
 \exp\left[
       \frac{\kappa_i}{g^2}
              \sum_{e\in W_i\cap D}|v_e|^2\right]\,
 \exp\left[
        \kappa_i\sum_{e\in W_i\cap G}|\phi_e|^2\right].        \tag{8}
\]
The second factor is retained even if the atom has already met a
bad cell. Its weak precision matrix is
\[
       W_i^{D}=2\kappa_i I_{W_i\cap G}
                      \le2\kappa_i I_{W_i}.                 \tag{9}
\]
Here the superscript only identifies the actual subset; it
does not enlarge a strong cut.

Equation (8) holds for every rough set and every selected list.
It uses no energy from an exterior positive action that was
not actually removed. All original compact restoration factors
\(e^{-T_D/g^2}\) remain inside their joint Haar integrals.

From (2)--(4),
\[
 \frac{\lambda_i}{\kappa_i}
     =\frac{\sqrt{\lambda_i}(D_i+1)}{\kappa_0}
               \le\frac12.                                \tag{10}
\]
The unmarked geometric budget is
\[
 b_i\le
       \frac{\lambda_i/\kappa_i}
                     {1-\lambda_i/\kappa_i}.                \tag{11}
\]
Marking a root anywhere in the complete union uses
\(\sum_{k\ge1}kt^{k-1}=(1-t)^{-2}\), exactly as in the
inherited coefficient-energy lemma. Consequently the full
rooted coefficient budget, before its trace charge, is at most
\[
                             \frac{4\mathcal M}{\kappa_0}.   \tag{12}
\]
There is no assumption of disjointness inside a joined activity.

## 4. The simultaneous compact and Gaussian reserves

For every selected family, (2)--(4) imply
\[
 p\sum_i2\kappa_i I_{W_i}
        \le2p\kappa_0\mathcal M I\le\frac{\delta_0}{32}I,
 \qquad
 \sum_i\kappa_i I_{W_i}
        \le\kappa_0\mathcal M I\le\frac{h}{64\pi^2}I.         \tag{13}
\]
This is a bound on the entire selected family. It is not a
product of separate integral estimates.

The inherited two weak scalar families satisfy
\(p\sum W_i\le\delta_0I/16\). Including the new family therefore
costs at most \(3\delta_0I/32<\delta_0I/2\).
After the original strong cuts the remaining tilted precision
is still at least \(\delta_0I/2\).

The corresponding individual trace cost is bounded by
\[
 \exp[\operatorname{Tr}W_i^{D}/\delta_0]\le e^{1/8},          \tag{14}
\]
because
\[
 \frac{\operatorname{Tr}W_i^{D}}{\delta_0}
 \le\frac{2\kappa_0\sqrt{\lambda_i}}{\delta_0}
 \le\frac{2\kappa_0\mathcal M}{\delta_0}
 \le\frac1{32p}<\frac18 .
\]
Thus the additional complete rooted primitive budget is
\[
            \boxed{\quad
            \frac{4e^{1/8}\mathcal M}{\kappa_0}
                          \le\frac{\epsilon_{\rm P}}2 .
            \quad}                                         \tag{15}
\]

On the compact coordinates, the inherited scalar growth is
at most \(h/(16\pi^2g^2)\sum|v_e|^2\). The new growth in (13)
raises this to at most \(5h/(64\pi^2g^2)\sum|v_e|^2\).
The original on-site action and the full principal-angle
chord inequality give
\[
 \frac{2h}{g^2}\sum_e
          \|1-e^{iv_e\cdot\sigma/2}\|^2
       \ge\frac{2h}{\pi^2g^2}\sum_e|v_e|^2.                 \tag{16}
\]
The coefficient left after both scalar families is therefore
\(123h/(64\pi^2)\). The original compact Gaussian integral
and rare event use, respectively, \(h/\pi^2\) and
\(h/(2\pi^2)\); their sum is \(96h/(64\pi^2)\).
They fit with an explicit remaining coefficient
\[
                              \frac{27h}{64\pi^2}>0.        \tag{17}
\]

In particular, the original dummy Gaussian denominator
\[
 \left[\frac{g^3}{16\pi^2}
                   \left(\frac{2\pi}{h}\right)^{3/2}
       \right]^{244}
\]
is unchanged. The exact per-bad-cell relative charge remains
\[
       \left(\frac{\pi^3}{2\sqrt2}\right)^{244}
                     \exp\left[-\frac{hr^2}{2\pi^2g^2}\right].
                                                               \tag{18}
\]
No global partition ratio is inserted. Every power of \(g\)
cancels in the same physical dummy normalization as before.

## 5. Complete component and moving-radius conclusion

Run the original nine primitive estimates with target
\(\epsilon_{\rm P}/2\). This means replacing that target by
its half in their explicit small-angle, source, ordinary-input,
tail and coupling restrictions. All those restrictions remain
positive and all their exact numerical counts are unchanged.
Add the new primitive family (15). The total is at most
\(\epsilon_{\rm P}\).

Expand (6) before compact integration and join factors by
their **full** supports. An energy atom that meets several
bad components joins them; it is never copied into separate
compact integrals. The whole-family bounds (13) survive both
support-overlap groupings and every admissible covariance
forest. The weak matrices get their additive trace charge,
and only original positive cuts get the original strong rank.
Fine Gaussian derivatives use the independent Gaussian
convolution in the inherited forest theorem. No derivative
of (1), a compact indicator or a hard cutoff is substituted
for that convolution.

The original Majorana forest, including its complete external
shift and scalar factor, can therefore be applied with exactly
the same source variables and weights. The final Gaussian
connected logarithm has the same constants. Conservatively,
the source's full-to-GOOD conclusion remains
\[
 \|W_{\rm full}-W_{\rm GOOD}\|_{\sigma/2}
       \le\frac{4\sigma}{9}
              \exp\left[-\frac{hr^2}{4\pi^2g^2}\right].       \tag{19}
\]
It includes the empty source coefficient.

The new energy-family choices are independent of \(g\).
For \(r(g)=r_cg^{3/4}\), use the explicit positive coupling
interval of the moving-radius theorem, with the same half
primitive target. Equation (19) becomes
\[
 \boxed{\quad
 \|W_{\rm full}-W_{\rm GOOD}\|_{\sigma/2}
       \le\frac{4\sigma}{9}
          \exp\left[-\frac{hr_c^2}{4\pi^2\sqrt g}\right].
 \quad}                                                     \tag{20}
\]
There is no additional \(81B_2/g^2\) term for the centered
energy family (5). It has been paid coefficientwise by
(8), (13) and (16), not bounded by a compact supremum.

Equation (20) does not admit a generic nonzero classical
scalar remainder. It admits precisely the complete energy
family (1)--(4), in addition to the original ordinary input
class. The restriction (4) is a quantitative condition on
the actual coefficients.

## 6. Constants and linear terms are retained

A homogeneous bound (1) forces its scalar value and first
fine derivative at \(v=0\) to vanish. For a general physical
classical atom, the exact identity is
\[
 R_i(v)=R_i(0)+R_i^{(1)}(v)
              +[R_i(v)-R_i(0)-R_i^{(1)}(v)].                \tag{21}
\]
Only the last bracket can be admitted by the centered theorem.

The full value \(R_i(0)\) is an exact external scalar
multiplicative factor. It can cancel from a full-to-GOOD
ratio at fixed coarse data, but it remains in the physical
output and its coefficient extraction.

The term \(R_i^{(1)}(v)\) depends on an integration variable.
It cannot be removed or placed outside that integration.
It must either belong to another verified input class,
be included in a separately controlled shifted Gaussian,
or cancel in the sum because the **complete** action has
been centered at its actual stationary point. Stationarity
of the old reference alone is insufficient.

The separate linear estimate in
[linear_classical_energy.md](linear_classical_energy.md)
gives one complete admitted class of such terms.
Neither (19) nor (20) by itself estimates the next-step
classical scalar value in (21).

## 7. Actual complete word estimates

For a full normalized unitary Wilson word with coefficient
\(c_W\), let \(n_W\) be its full fine-link occurrence count,
including repeated links and inverse occurrences.
Along the exact path \(U_e(t)=E_e e^{itv_e\cdot\sigma/2}\),
unitarity and the product rule give
\[
 \left|\frac{d^2}{dt^2}
      c_W\,\frac{\operatorname{Tr}W(U(t))}{2}\right|
 \le |c_W|\left(\frac12
                  \sum_{\text{occurrences}}|v_e|\right)^2
 \le\frac{|c_W|n_W^2}{4}
                         \sum_{e\in W}|v_e|^2.              \tag{22}
\]
The normalized trace is bounded by the matrix norm.
Taylor's integral identity with
\(\int_0^1(1-t)\,dt=1/2\) therefore proves
\[
 \left|c_W\frac{\operatorname{Tr}W(U)}2
        -\text{its full value}
        -\text{its full linear part}\right|
 \le\frac{|c_W|n_W^2}{8}
                         \sum_{e\in W}|v_e|^2.              \tag{23}
\]
The exact homogeneous quadratic has the same bound. If it
is retained separately, the **entire** degree-at-least-three
remainder has the global bound
\[
                    \frac{|c_W|n_W^2}{4}
                         \sum_{e\in W}|v_e|^2.              \tag{24}
\]
There is no truncation of the original word in (23)--(24):
all removed pieces occur separately in its exact identity.

These are global real-compact word bounds. For complete
coarse Taylor coefficients, replace the real coefficient
bound by the actual absolute coefficient majorant of
the full ordered word and all its external transports.
If every fixed-background factor has that coefficient
majorant, the same product-rule proof gives (22)--(24)
coefficient by coefficient. The actual full supports and
word occurrence counts are retained.

A real bound on a word does not itself supply this analytic
majorant. In particular real boundedness of a coefficient
does not bound its analytic Taylor sum. Nor does (23)
automatically handle the transition part of a guarded
nonlinear stationary substitution. Its exact near/far
energy envelopes and complete support moment must be
proved by the corresponding guarded composition theorem.

For a finite list of uncomposed words at a fixed real
background, (23) gives the concrete moment
\[
 \sup_x\sum_{W:x\in Y_W}
       e^{1024a|Y_W|}(3|W|+1)
                 \sqrt{|c_W|n_W^2/8},                      \tag{25}
\]
or twice the energy coefficient for (24).
Checking (4) for (25) is a numerical finite-parameter
inequality with no \(g^{-2}\) loss. Infinite word lists
require actual convergence of (25); ordinary absolute
word summability is not silently promoted to square-root
summability.

## 8. Remaining physical application

This resolves the compact-cap mismatch for the entire
centered energy class and supplies a precise test for
a complete classical word family. It retains the
actual normalization and the subset-dependent exterior
energy that a total real-action comparison would miss.

The actual generated family must still satisfy that
coefficient/support test, including its stationary and
guarded composition, complete scalar value and linear
part. Next-radius inclusion, critically normalized
composite sources and the interacting Ward trajectory
remain additional obligations. The score stays at 40.

A separately attributed mathematical review and the
exact finite checks are recorded in this packet's index.
