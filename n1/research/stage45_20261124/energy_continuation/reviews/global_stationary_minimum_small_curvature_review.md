# Independent review of the global stationary minimum on the intrinsic curvature domain

25 November 2026 UTC. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, separate agent curved_step.
Parent Issue 72; Wilson–Majorana.
Canonical input: 8316bf4e302d1e3c734f433907e174c983628666,
tree 14cf174860b37f6849d2dcc1cd18ddabf35d5ee9.

This is an independent AI proof and scope review, not external human
refereeing or formal verification.

## Reviewed text and decision

Reviewed file:
[global_stationary_minimum_small_curvature.md](../scalar/global_stationary_minimum_small_curvature.md).
Reviewed Git blob: 850243d8d8b7f7f679fb087e0e46ea664f279d16.

**Decision: approve the global minimum and complete analytic-value
statements on the stated uniform intrinsic small-curvature domain
for one canonical-input step.** In particular the proof removes the
total-action restriction from the earlier sufficient criterion.
The constants are uniform in the starting canonical reference depth,
the compatible finite volume, the stated coupling interval, and
allowed coarse holonomies.

I read every input used in the new deduction and independently verified
the seven canonical Git blobs listed in its Section 8. The concurrent
PR 71 history result is not an input to this proof. No numerical
finite-volume replay is needed or asserted for the analytic deduction.

## 1. The action, mean and domain are the actual common ones

The action is precisely
\[
 \mathcal S_j(U;\bar U)=S_j^+(U)+\sum_aV_{g,a}(U,\bar U).
 \tag{1}
\]
The dimensionless kernel potential is the same normalized potential
as in the variational comparison and the all-depth stationary theorem.
The finite-width Haar denominator and its common baseline factor
remain exact. There is no change to the next coupling and no
substitution of the zero-width kernel.

The mean in the proof solves the fine stationary equation of (1)
with the entire positive reference. It is independent of the later
length split. Its absolute logarithm relative to the original real
staircase includes its nonzero constant coefficient.

The domain in equations (4)–(8) of the reviewed note contains every
requirement needed from the existing guarded construction. In
particular its curvature bound implies the finite-list positivity
bound, its common smaller coarse radius controls the complete mean
composition, and its Jacobian row bound is at most \(1/4\).
All constants in the atom moment, guard radius and tail composition
are fixed before choosing a finite length cutoff.

The exact reserve implication is
\[
 \theta D_0\mathcal M_Q^2
 \le\frac{\kappa_Q\mathcal M_Q}{2}
 \le\frac h{256\pi^2}.
 \tag{2}
\]
It follows from the two displayed existing restrictions
\(\theta\le\kappa_Q/(2D_0\mathcal M_Q)\) and
\(\kappa_Q\mathcal M_Q\le h/(128\pi^2)\).
No additional volume-dependent smallness condition is inserted.

## 2. Coverage of every compact fine field

At real coarse arguments, the complete stationary iteration is real,
and the near-identity logarithm \(A_e\) is in the Lie algebra of
\(\mathrm{SU}(2)\). The actual guard is a continuously differentiable
function of compact link chords. It has no principal-angle branch
dependence. Thus
\[
                 F_{t,e}(U)=e^{t\chi_e(U)A_e}U_e
 \tag{3}
\]
maps the whole compact nonforest product to itself for every
\(0\le t\le1\).

The complete Maurer–Cartan differential is \(1+t\mathcal J\).
The uniform row bound \(1/4\) makes it invertible everywhere.
Consequently the image of \(F_1\) is open by the local inverse
theorem and closed by compactness. The target product is connected,
so the image is the entire compact product.

The derivative determinant is real, never vanishes and is positive
at \(t=0\); it therefore stays positive. The homotopy has degree
one. The resulting compact covering has one sheet, so the stronger
global diffeomorphism statement is also justified.

Every guard equals one at the staircase. Hence \(F(E_0)=U_{*,j}\).
The original forest variables are unchanged by the map. Gauge
invariance and the exact root-fixed forest change identify a minimum
of the nonforest representative with a minimum in the full original
space, leaving the original Haar orbit variables in the integral.

## 3. The finite-cutoff identity has no uncanceled force

The centered retained atoms and centered tail are those in
[all_depth_guarded_action_matching.md](../../../stage40_connected_20261124/compact/all_depth_guarded_action_matching.md),
equations (2)–(5). The tail includes the full stationary constant
and its whole homogeneous fine-linear Taylor polynomial.
Only the sum of retained and tail linear polynomials vanishes.
The finite positive reference is not assumed to be stationary.

For every finite \(L\) retaining the fixed core and local atoms,
the exact equality is
\[
 \mathcal S_j(F(v);\bar U)-\mathcal S_j(U_{*,j};\bar U)
 =S_{E,j,\le L}(v)+\sum_{i\ {\rm retained}}Q_i(v)
                                      +T_{{\rm tail},L}(v).
 \tag{4}
\]
The left side, \(F\), the mean, the guards and all small-domain
constants are identical for all such \(L\).

The direct finite-list comparison in
[all_depth_relative_centering.md](../../../stage40_connected_20261124/compact/all_depth_relative_centering.md),
equations (9)–(13), supplies an onsite coefficient \(2h\) uniformly
in \(L\). This uses its finite-list constant \(C_{\rm fin}\);
it does not silently cut an infinite error atom with a finite collar.
On the full principal domain,
\[
 S_{E,j,\le L}(v)
 \ge2h\sum_e\|1-e^{iv_e\cdot\sigma/2}\|_{\rm op}^2
 \ge\frac{2h}{\pi^2}\sum_e|v_e|^2.
 \tag{5}
\]

## 4. The perturbation sum uses the actual entire atom moment

The complete guard moment in the canonical guarded-action input
includes every physical positive-reference word, the fixed core,
the full normalized kernel list, and their enlarged fine supports.
Its constants \(K,\mathcal M_{\rm kernel},\mathcal M_Q\) do not
depend on \(L\).

For each fine link, its anchor belongs to every declared support
whose fine guard contains that link. The nonnegative moment gives
\[
 \sum_{i:e\in W_i}M_i
 \le\left(\sum_{i:e\in W_i}\sqrt{M_i}\right)^2
 \le\mathcal M_Q^2.
 \tag{6}
\]
This is a consequence of an explicitly proved moment for the original
positive atom list. It does not infer such a moment from the ordinary
norm of an unknown generated interaction.

The full compact bound for each \(Q_i\), including its constant and
linear subtractions, is
\[
 |Q_i(v)|\le\theta D_0M_i\sum_{e\in W_i}|v_e|^2.
 \tag{7}
\]
Its far-guard case uses a principal-angle square to pay the complete
three-term expression; it is not restricted to a fine Taylor ball.
Summing (7), then using (6) and (2), gives
\[
 \left|\sum_{i\ {\rm retained}}Q_i(v)\right|
             \le\frac h{256\pi^2}\sum_e|v_e|^2 .
 \tag{8}
\]
Remote mean coefficients are still evaluated by their complete
convergent series. They do not create new fine integration coordinates
in \(W_i\). The reviewed text correctly distinguishes this real scalar
inequality from a complete rooted coefficient estimate for generated
interactions.

## 5. The centered-tail limit is sufficient and has the correct order

The canonical tail estimate includes both stationary constants and
the entire linear principal-angle term:
\[
 \|T_{{\rm tail},L}\|_{{\rm env},{\rm root}}
 \le C_t(2+8/r_t)B_t e^{-m_t(L-8)/4}.
 \tag{9}
\]
All parameters and the full mean in this bound are independent of
\(L\). At fixed volume, summing the rooted norm over the original
\(81|\Lambda_{\rm coarse}|\) fine sites bounds the full tail and
proves its uniform compact convergence to zero.
No exchange with an infinite-volume limit is used.

Substituting (5) and (8) into the exact finite-\(L\) identity (4)
and taking that limit gives
\[
 \mathcal S_j(F(v);\bar U)-\mathcal S_j(U_{*,j};\bar U)
 \ge\frac{511h}{256\pi^2}\sum_e|v_e|^2,
 \qquad 2-\frac1{256}=\frac{511}{256}.
 \tag{10}
\]
There is no residual fixed \(g^6\) error in (10). The same constant
and domain apply at every compatible finite volume because they
were independent of the fixed volume before the limit.

At a principal-coordinate boundary, each angle norm is still at
most \(2\pi\). The individual linear subtractions may depend on the
chosen axis, but their complete sum is exactly zero. The physical
map is a function of the compact field itself, so the proof omits
no boundary configuration.

Surjectivity applies (10) to all original compact fine fields.
The right side vanishes only at \(v=0\), proving the stated unique
root-fixed global minimizer.

## 6. Analytic consequence and the precise retained scope

The global real minimum now equals the already constructed complete
stationary scalar function on the stated intrinsic curvature domain.
Equation (1) of
[all_depth_reference_budget.md](../../../stage40_connected_20261124/extraction/all_depth_reference_budget.md)
therefore gives its analytic extension the fine-rooted budget
\(2\mathcal M_S\), including its scalar constant. The coarse-root
conversion gives \(162\mathcal M_S\). This is the analytic extension
of the real minimum; no complex action is minimized.

The all-compact Wilson comparison remains valid outside that analytic
domain as well. The proof thus identifies one actual continuous
variational reference with its uniform local analytic branch near
every admitted curved base, including all allowed holonomies.

This identifies the reference for one canonical-input step. It does
not provide a positive cut decomposition for the newly generated
reference, admit it as a next canonical input, or extend the separate
flat-tube compensation and pair-reserve coefficient bounds to curved
backgrounds. The actual interacting history, complete normalized
rough/source joining and signed mass trajectory remain separate.
All determinants, full Pfaffians, Haar factors, original sources,
contact terms and all 68 extraction channels remain in the density.

No frozen criterion or score is changed by this review.
