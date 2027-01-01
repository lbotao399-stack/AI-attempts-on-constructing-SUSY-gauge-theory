# Continuation before the removal of the cutoff

## 1. The common orientation

Use the lattice of `Paper.Target` with \(N\) fermion sites and \(2N\) gauge sites along each axis. Let \(p=0\) stand for the four antiperiodic seams opposite the origin, and \(p=1\) for the periodic gluino with a unit of magnetic flux. All plaquette factors, including the cutoffs, use the signed plaquette in the second case. Let \(A_p\) be the sum of half the real traces of the \(Q=6(2N)^4\) plaquettes with ordered directions \(i<j\). Write \(C_p\) for the product of the cutoff factors.

The links that enter the gluino are `Paper.fermionLinks`. Where \(C_p\ne0\), the existing plaquette estimates put those links in the regular set. On that set let \(r_p\) be the ratio of the massless Pfaffian to the fixed charge-conjugation Pfaffian with the pairing `Paper.pairs N`. The sign of the Pfaffian cannot be recovered from its square alone. [Orientation](TargetVacuumContinuation/Orientation.lean) and [Spin](TargetVacuumContinuation/Spin.lean) compare the actual Berezin coefficient with `massIntegral N`. The multiplier is exactly \(r_p\), real and nonnegative. The antiperiodic observable is the unit.

For the periodic case [Polar](TargetVacuumContinuation/Polar.lean) obtains the unitarity of the sign of the Hermitian Wilson kernel from `periodic_form` and the grading. The spectral argument in [Gap](TargetVacuumContinuation/Gap.lean) then excludes zero. This proves continuity of the sign on the regular set using functional calculus on the complement of zero. It does not require a single spectral decomposition varying continuously with the links. These facts imply continuity of the ratio on the regular set. Setting the density \(w_p=C_p r_p\) to zero on the complementary region gives a nonnegative integrable function on the original Haar space. See [Densities](TargetVacuumContinuation/Densities.lean). In particular no derivative of the cutoff is taken in the argument below.

## 2. A single integral at every complex argument

For \(z\in\mathbb C\) define
\[
 Z_p(z)=\int e^{z A_p(U)} w_p(U)\,dU.
\]
For real \(x\) this is the *actual* normalized partition function in [Twisted/Defs](../target_reconstruction_20261230/TargetReconstruction/Twisted/Defs.lean), with normalization by the mass integral only. This identity comes from equality of the integrands after multiplication by `massIntegral N`. It holds for every \(N\) and \(x\). No ratio of expectations, coupling-dependent orientation or blocked normalization enters.

For any bounded real statistic \(S\), an integrable weight \(w\), and \(z\) in a compact set, each derivative has integrable majorant
\[
  C^j e^{|\Re z|C}|w|,\qquad |S|\le C .
\]
The local majorant uses a fixed bound on \(|\Re z|\) in a neighbourhood. [Differentiate](TargetVacuumContinuation/Differentiate.lean) and [Moments](TargetVacuumContinuation/Moments.lean) prove the derivative formula by differentiating the integral and iterating. Nonnegativity of \(w_p\) bounds the modulus on a vertical line by the unmodified integral at the real part. A zero on the real axis would require a vanishing density almost everywhere.

## 3. The fine volume in the strip

For \(g\in SU(2)\) one has
\[
 1-\tfrac12\Re\operatorname{tr}g
   =\tfrac14\Re\operatorname{tr}((g-I)^*(g-I))
   \le\tfrac12\|g-I\|^2.
\]
The support condition gives \(\|g-I\|\le10^{-3}\) for each active signed plaquette. With \(m=Q(1-1/4000000)\), \(d=Q/4000000\), one therefore has \(|A_p-m|\le d\) wherever \(C_p\ne0\). [Width](TargetVacuumContinuation/Width.lean) clips the statistic outside this support, which leaves its weighted integral unchanged.

Write \(Z_p(z)=e^{mz}R_p(z)\). The same calculation gives
\[
 |R_p^{(j)}(x+iy)|\le d^j R_p(x),\qquad
 \Re R_p(x+iy)\ge \cos(d|y|)R_p(x)\quad(d|y|\le\pi).
\]
Consequently \(d|y|<\pi/2\) is zero-free for A. For P the same statement follows from a single positive real reading at this size. This packet leaves that reading explicit. The width is measured in bare coupling. No uniform disk in the schedule variable follows.

## 4. Quantifiers of the schedule estimate

For a schedule \(l\), a period index \(i\) and a depth \(j\), the two replacements are
\[
  e^{-u_{lij}(z)} Z_p\bigl(b_{lij}(z)\bigr)
\]
at \(N=P.n\ l\ i\ j\). [Compose](TargetVacuumContinuation/Compose.lean) uses the holomorphic running coupling already entered in the schedule as a function, the explicit hypothesis `b_hol` on that function and a holomorphic extension of its *common* scalar. The raw extension above concerns the bare coupling only. [Agreement](TargetVacuumContinuation/Agreement.lean) proves uniqueness by accumulating from the right at the lower endpoint of the real interval. A nondegenerate interval contained in the closed radius suffices because its lower endpoint lies in the open disk.

For the original real data, the remaining growth estimate is precisely
\[
 \exists M\ \forall l,i,j\ \forall |z|<P.R\ \forall p,\quad
 |Z_p(b_{lij}(z))|\le \exp\{M V_i+\Re u_{lij}(z)\}.
\]
The same \(M\) must work for both choices of \(p\). [Size](TargetVacuumContinuation/Size.lean) proves the equivalence for the replaced schedules. Conversely, if the original schedules satisfy `Estimates`, their bound transfers by uniqueness. The real-interval identity preserves `At` and `Seen` for every sequence and the same values. The [array proof](TargetVacuumContinuation/One.lean) restricts to the original real window before transferring the almost-everywhere condition. In particular the common subsequence chosen before the real parameter is unchanged.

## 5. What remains on the paper route

[Limits, Lemma 3.1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2e97461b9f014df3bc7966fed8cb1117a76dcf6a/proofs/matter/limits.md#L266) bounds the terminal vectors, the regular exponent and the sum over exceptional supports. [Energy, Lemma 2.1(c)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2e97461b9f014df3bc7966fed8cb1117a76dcf6a/proofs/matter/energy.md#L118) compares the extracted scalars in the two ensembles. Those are estimates on the interacting arrays. The above finite integral does not furnish them. In particular \(Q\) grows at fixed physical period, whereas the requested \(V_i\) does not grow with the cutoff. The claim concerns the analytic part of `Schedules.Estimates.size` only. Nothing here establishes the initial parameters, their nonlinear adjustment in the article, the magnetic floor, or the sign at bounded deficit.
## Related calculations

The [earlier Step 14 split](../lattice_gap_dag_20261229/LatticeDag/Split/Partition.lean) and [the two composition formulas in the source archive of #2839](../dot_actual_old_compact_stationary_local_Q_common_frame_bare_marked_20270101/B7SourceOnly/B7ActualOldOriginalPartitionSizeCommonScalarEntire432.lean) use the `LatticeDag.Energy` family. The latter formulas take the entire functions A and P as parameters. The present proof constructs A and P for `Paper.Target` and `TargetReconstruction` from their own link integrals. It allows the scalar to have initially been supplied on the real interval only, requires its holomorphic extension, and carries a single estimate through the schedule index and the original selected-array clause. No cross-model identification is used.
