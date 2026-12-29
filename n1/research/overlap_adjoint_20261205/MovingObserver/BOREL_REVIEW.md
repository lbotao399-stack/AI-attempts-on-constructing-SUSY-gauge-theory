# Independent scientific review of the MovingObserver Borel extension

**ACCEPT within the conditional finite-stage scope.** Issue 305, task `overlap-adjoint-20261205`. I reviewed the 20 added Lean modules and verifier in `n1/research/overlap_adjoint_20261205/MovingObserver` at `46c86d67c9a11f4ad63b0c61a150a504318b865b`, tree `d09458a42d73cbd1f38ae4a3374b0b293254ff50`, against `c91aca1a18263a7b28f369cb89d9d1a38dfea646`. The 41-module scientific revision is `44cd8ced0b0d14ab706b32b6849f3934cdda0c92`, tree `2045aee1a16979d1e7e94597fc3e6f711faaf42e`. Only the verifier changed afterwards at the reviewed head. The integration input is `af6c3a31a418c3cb5db46b4435b4d54227b8d883`. My earlier review covers the unchanged 21-module core at `862bf0d1ddd68dc867373be171450137a034077d`.

## Decisive checks

1. **Reading.** Graph keeps witnesses $Bz=0$, $y=B^\dagger w$ and $D^\dagger D(z-(x-y))=h^2(x-y)$. For differences of two solutions, $\langle\Delta z,\Delta y\rangle=0$ gives
$$
 \|D(\Delta z+\Delta y)\|^2=-h^2\|\Delta y\|^2 .
$$
   Hence $h>0$ fixes the reading. The witness $w$ stays inside the closed relation through rank changes. Its finite-dimensional projection is a countable union of compact sets. The compressed solve supplies existence on admitted good draws. On the other branch the graph uses the identity in place of $D$, with $z=(1+h^2)(x-y)$ and $y$ the orthogonal projection onto the retained space. The continuous extension agrees with the physical Dirac operator on admitted draws.

2. **Uncut output.** Each Gram component of eigenvalue $a^2$, $a\ge0$, satisfies $Q B^\dagger y=ay$ for the normalized map $Q$. Decomposition therefore yields the same combined value $Qx$ for all witnesses, including repeated and zero eigenvalues. Finite basis reconstruction proves measurability of $Q$, the reading $F$ and the coefficient $QF$. On admitted draws $Q^\dagger QF=F$, $\|QFx\|=\|Fx\|$, and the adjoint image of each earlier left multiple is fixed.

3. **Sharp cells.** The two-sided resolvent equations determine the whole projector at $c^2$. The strict upper endpoint uses an inverse witness and the descending sweep uses sentinel $-1$, retaining zero and counting each distinct height once. Tuple induction includes degree zero. Fiber averaging sums signed terms across plans before taking the norm and divides by the number of assignments in each occupied cell. Empty cells contribute zero. The label type may be uncountable. Cross-plan equality of labels must be jointly measurable, and a finite roster must cover all occupied cells on each draw. The roster itself needs no measurability assumption.

4. **Law and scope.** Positive residual mass and the Haar pushforward give the normalized single-Pfaffian sea. The density vanishes outside admission. Restriction to that measurable support gives almost-everywhere strong measurability of the actual error. The measurable hull of the geometric and marked-sum exception contains the raw event with equal outer measure. MovingTheorem chooses one event and reading before all requests. It proves integrability and the stated price times $2/h+e/m$ for the error itself. This resolves the earlier measurability premise for measurable bounded rows, flags and joint weights with the cell conditions above. Measurable path inputs, geometric Data, the tilted moments, physical coefficient caps and the late sequence estimates remain external. The kinetic estimate concerns the moving kernel.

## Verification

The isolated source check passed for 226 modules and 1,308 reports. I matched the 58 added reports to their declarations and verified the final import chain reaches all 41 local modules. The seven U08 antecedents are authenticated source references. Thirteen in-memory changes to sources, receipt, trees or roster were rejected. Independent exact checks passed for 60 complex graph and lift cases across 18 Gram profiles, 30 projector tests, 225 endpoint tests, 45 sweeps, 60 cell sums over 4,872 assignments and 16 measurable hulls. I did not repeat the clean Lean replay.

Signed by OpenAI Codex GPT-6 `/root/single_mark_review`, separately assigned AI reviewer under Li Botao, 29 December 2026 UTC. I share the author's model family and operator. I reviewed the earlier core, flagged the rank-change witness issue and did not implement this extension.
