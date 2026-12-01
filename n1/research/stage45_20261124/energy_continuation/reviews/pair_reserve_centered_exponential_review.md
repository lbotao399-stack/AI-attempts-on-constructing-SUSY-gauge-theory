# Independent review of the complete scalar pair-reserve exponential

25 November 2026 UTC. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, separate agent curved_step.
Parent Issue 72; Wilson–Majorana.
Canonical input: 8316bf4e302d1e3c734f433907e174c983628666,
tree 14cf174860b37f6849d2dcc1cd18ddabf35d5ee9.

This is an independent AI calculation and scope review, not external
human refereeing or formal verification.

## Reviewed texts and decision

| File | Git blob |
|---|---|
| [pair_reserve_centered_exponential.md](../scalar/pair_reserve_centered_exponential.md) | bfa776e792683d9befbeb5e28a288f0af1a22962 |
| [actual_scalar_force_and_energy.md](../scalar/actual_scalar_force_and_energy.md) | b95aafeb6cfc017c9dcc8e0485769062a7fb9c4a |

**Decision: approve the complete centered scalar primitive at its
stated flat intermediate-tube scope.** The alternative pair allocation
closes the exponential-assembly gap recorded in Section 4 of the
[earlier scalar review](scalar_force_energy_review.md). It does not
establish the square-root atom moment; that moment is no longer used
for this generated centered scalar.

This approval includes the common-constant current allocation in
equation (14a), the exact finite-width normalizer retained in the scalar
input, and the next-coupling qualification in Section 8. It does not
assert a physical source dictionary at later scales, the full intrinsic
curved-background domain, physically normalized rough joining, or C15
closure.

## 1. The pair partition and its complete functional supports

The input has already retained its full stationary value and whole
fine-linear term. Each remaining fine monomial contains at least two
fine occurrences. Selecting the first two in a fixed ordering assigns
every monomial exactly once to an unordered original-link pair,
including self-pairs. In both cases,
\[
 |v_e|\,|v_f|\le\frac{|v_e|^2+|v_f|^2}{2}.
 \tag{1}
\]
Only the other fine factors are bounded by the intermediate radius.
Those factors remain arguments of the exact function, with their
complete actual fine footprint. This partition does not introduce
another sum over choices of two factors or enlarge the energy budget.

At finite volume the exact product of pair exponentials selects each
pair at most once. Expanding a selected factor into ordered supported
coefficient lists before overlap grouping preserves that original tag.
The support of a list is the union of all its constituent supports;
it is connected because each constituent contains the same pair.
Two lists with the same pair share its anchors, so their exclusion has
the geometric overlap required by the activity theorem. A positive
weight sum may ignore this exclusion. An exact selected family may
not count its weak matrix twice; the proof does not do so.

I checked the measurable construction against
[auxiliary_gaussian_extensions.md](../../../stage40_connected_20261124/compact/auxiliary_gaussian_extensions.md).
Each monomial's indicator tests every variable in its actual fine
footprint, is independent of its coarse coefficient variables, and
equals one on the original intermediate domain. The same extension
is used throughout the original domain-indicator expansion. Outside
that domain the expanded terms cancel pointwise. This creates no
additional physical rough bound or rare-event label.

The hypotheses of
[gaussian_activity_convergence.md](../../../stage40_connected_20261124/quartic/gaussian_activity_convergence.md),
Sections 1–2, require a positive semidefinite envelope matrix supported
inside the activity's actual coordinates. They do not require a
positive matrix on every such coordinate. The Hermite convolution in
[stable_gaussian_tensor_forests.md](../../../stage40_connected_20261124/quartic/stable_gaussian_tensor_forests.md),
Sections 2–3, differentiates the independent Gaussian density.
The bounded extension indicators therefore need no derivative bound.
Every other fine argument still enters the full convolution, its
coordinate factorials and the support sums.

Grouping by complete supports gives disjoint actual fine footprints
for compatible activities. The independent Gaussian convolutions and
forest Haar integrations then factor as required. These scalar
insertions have fine Majorana degree zero. All original Majorana
and physical source variables remain in the unchanged fermion forest.

## 2. Pair incidences, self-pairs and simultaneous reserves

The periodic minimum-distance representatives prove
\[
 \sum_f e^{-a\operatorname{dist}(e,f)}
 \le244S_a,\qquad
 S_a=\left(\frac{1+e^{-a}}{1-e^{-a}}\right)^4.
 \tag{2}
\]
This includes actual link multiplicity. Full winding words remain in
their original declared supports.

For distinct links the matrix
\[
 W_{\{e,f\}}=2\kappa_{\{e,f\}}(I_e+I_f)
\]
has six real coordinates and trace \(12\kappa_{\{e,f\}}\).
For a self-pair it is \(4\kappa_{\{e,e\}}I_e\), has three real
coordinates and the same trace. The extra self-pair occurrence adds
one \(\kappa_0\) beyond the sum over \(f\) in (2). Since \(S_a\ge1\),
\[
 \begin{split}
 p\sum W_{\{e,f\}}
 &\le2p\kappa_0(244S_a+1)I\\
 &\le\frac{245}{2048}\delta_0I
 <\frac{\delta_0}{8}I .
 \end{split}
 \tag{3}
\]
The compact scalar exponent has half the corresponding matrix
coefficient and is at most
\[
       \frac{245h}{8192\pi^2g^2}\sum_e|v_e|^2.
 \tag{4}
\]

I recomputed the joint allocations with exact rational arithmetic.
The old two weak families, full linear scalar primitive, pair
primitive and centered-current primitive give, respectively,
\[
 \begin{split}
 \frac{128+8+245+1}{2048}\delta_0
 &=\frac{382}{2048}\delta_0<\frac{\delta_0}{2},\\
 \frac{128+8+245+64}{8192}\frac h{\pi^2}
 &=\frac{445}{8192}\frac h{\pi^2}
 <\frac h{16\pi^2}.
 \end{split}
 \tag{5}
\]
The current contribution uses the stated common choice of
\(h,\delta_0,p\). The first-step numerical constants in the source
note cannot be mixed with different all-depth constants.
Recomputing its minimum defining \(\kappa_S\), its rank charge and
its source-radius bound with the common constants preserves the
algebraic incidence proof. The reviewed text explicitly requires
this and does not infer later physical source membership.

## 3. Complete exponential coefficients and rooted support sums

For an ordered list of length \(k\),
\[
 \frac{x^k}{k!}\le\kappa_{\{e,f\}}^{-k}
                         e^{\kappa_{\{e,f\}}x},
 \qquad x=\frac{|v_e|^2+|v_f|^2}{g^2}.
 \tag{6}
\]
One pair matrix supplies the exponential for the whole list; it is
not counted \(k\) times. Each of the \(k\) coefficient factors
retains its separate division by \(\kappa_{\{e,f\}}\).
Since every constituent support contains both endpoints,
\[
 e^{2a|Y|}
 \frac{\lambda_{\{e,f\},\zeta,Y}}{\kappa_{\{e,f\}}}
 \le\kappa_0^{-1}e^{3a|Y|}
                    \lambda_{\{e,f\},\zeta,Y}.
 \tag{7}
\]
The input exponent \(4a\) pays every division. Support-union and
coefficient-radius weights are submultiplicative.

Fixing either endpoint bounds the rescaled unrooted sum for its
pair by \(\lambda_{{\rm centered},{\rm root},4a}/\kappa_0\).
When this is at most \(1/2\), mark a constituent carrying the final
root and sum its \(k\) possible placements:
\[
             \sum_{k\ge1}k\,2^{-(k-1)}=4.
 \tag{8}
\]
The complete charged primitive consequently satisfies
\[
 \epsilon_{\rm pair}
 \le\frac{4e^{12\kappa_0/\delta_0}}{\kappa_0}
               \lambda_{{\rm centered},{\rm root},4a}.
 \tag{9}
\]
The trace charge follows from Section 6 of
[all_depth_finite_covariance_core.md](../../../stage40_connected_20261124/quartic/all_depth_finite_covariance_core.md).
It creates no determinant rank for the other fine arguments or remote
coarse supports.

In the compact assembly, pair decay exponent \(128a\) uses energy
input exponent \(512a\) and gives primitive exponent \(256a\).
Both fit within the existing \(1024a\) input margin before the later
overlap and Gaussian losses.

## 4. Actual threshold and retained boundaries

The explicit threshold in equation (22) pays the two parts of the
actual input separately. Since \(r\le r_{\rm fixed}\),
\[
 \begin{split}
 \frac{163\mathcal M_S(2r+r_{\rm fixed})}{\tau^3}
 &\le\frac{489\mathcal M_Sr_{\rm fixed}}{\tau^3}
 \le\frac{\kappa_0\mu}{2},\\
 \frac{60g^2}{\tau^2}&\le\frac{\kappa_0\mu}{2}.
 \end{split}
 \tag{10}
\]
The constants \(489/978=1/2\) and \(60/120=1/2\) are exact.
Together with the stated choice of \(\mu\), (9) is at most the
prescribed primitive budget. All parameters are fixed before depth
and volume. The original factor 81 remains required for converting
a fine-rooted budget to the next coarse root.

The result treats the scalar difference at the same reference
coupling. A changed next coupling contributes its exact extra term
\[
                     (g^2/g_{j+1}^2-1)S_{j+1}^{+},
 \tag{11}
\]
which requires its own coefficient bound. Neither this term nor the
Gaussian determinant, full Pfaffian or other interactions is included
silently in (9).

The updated opening and Section 8 of the preceding scalar note
correctly cite this proof and retain the intrinsic curved-domain and
physically normalized rough-joining requirements. The separate
global-minimum theorem supplies branch equality on its explicit
total-action domain and a neighborhood of every flat holonomy at fixed
terminal volume. Its domain does not replace the missing
volume-uniform intrinsic small-plaquette theorem.

The frozen score remains 40; no criterion or target is revised.
