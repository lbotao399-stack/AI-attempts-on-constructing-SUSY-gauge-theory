# Singular time-first pivot on actual Wilson gauge fields

At \(m=-1/2\), keep the time-diagonal spatial Wilson Laplacian and isolate a one-way temporal spin pivot
\[
F_t=B_t\psi_t-U_{t-1}\psi_{t-1},\qquad B_t=\tfrac12 I+W_{s,t}.
\]
The spatial derivative terms coupling spin sectors are not included in this pivot. Around the time circle, the exact AP closure contains \(I+M\), where \(M\) is the ordered product of \(U_{t-1}^\dagger B_t\) from the backwards recursion. The plus sign is from the one AP seam, not a choice made separately at the two Ward cuts. At flat spatial momentum zero, the closed pivot with \(B_t=I/2\) has inverse norm at most 2. Cutting it first into an open triangular chain instead produces a \(2^N\) endpoint inverse entry.

## Exactly flat obstruction for every period divisible by six

Use identity spatial links and the constant temporal SU(2) link \(\operatorname{diag}(e^{i\pi/(2N)},e^{-i\pi/(2N)})\). Every plaquette is identity. Its charged adjoint eigenphase \(\pi/N\) cancels the antiperiodic momentum \(-\pi/N\). If \(6\mid N\), choose spatial momentum \((\pi/3,0,0)\); the time pivot has \(B_t=1/2+1-\cos(\pi/3)=1\) while the effective temporal shift is one, so both temporal spin pivots are singular. Yet the full Wilson singular square on every Fourier color and spin is
\[
\big(-\tfrac12+\sum_\mu d_\mu\big)^2+\sum_\mu d_\mu(2-d_\mu)=\tfrac14+\sum_\mu d_\mu+2\sum_{\mu<\nu}d_\mu d_\nu\ge\tfrac14,
\]
where \(d_\mu=1-\cos p_\mu^\mathrm{eff}\). This rules out a uniform scalar one-way Schur inverse even on flat support; there is no corresponding zero of the full Wilson operator.

## Noncommuting time product at all admissible periods

There is a second closed-pivot obstruction distinct from the open-chain loss and requiring no spatial \(\pi/3\) mode. Use spatially constant SU(2) links and set all temporal gauge links to identity, preserving the antiperiodic fermion boundary condition. The spatial Fourier zero block is invariant. A spatial adjoint link of rotation angle \(\theta\) about the unit color axis \(v\) contributes \((1-\cos\theta)(I-vv^T)\) to \(W_{s,t}\) at that momentum; this follows by averaging the shift with its transpose. On four successive time slices use all three spatial links rotating about a common axis within one fixed color plane, with \(\cos\theta=1-b/3\). Select the axes in order so their orthogonal lines in the plane have angles \(0,\pi/4,\pi/2,3\pi/4\). The resulting four \(B_t\) in that plane are \(\tfrac12 I+bP_j\) with \(P_j\) the four rank-one line projections. The perpendicular line decouples. At every other slice use the three orthogonal axis rotations with \(\cos\theta=3/4\), giving \(B_t=I\) on the entire color zero-momentum block.

For the four-step plane product \(M(b)\) in that order, direct \(2\times2\) multiplication gives
\[
\det(I+M(2))=657/256,\qquad \det(I+M(3))=-959/256.
\]
Reading the time product in the reverse order transposes it and leaves these determinants unchanged. All one-step operators remain positive definite; continuity supplies a \(b\in(2,3)\) with an exact AP pivot zero, on each admissible period \(N\ge36\). The angles specify legitimate adjoint SU(2) transports because each rotation has an SU(2) lift. The fields are not asserted to obey a small-plaquette constraint or to dominate the original law.

This is a zero of a proposed spin-diagonal **pivot**, not a zero of the complete Wilson matrix: omitted spatial kinetic spin mixing can move it. Thus positivity of \(B_t\) and closing the physical AP seam do not justify dividing by this time-first pivot uniformly in the original gauge integral. If the temporal holonomies preserve a common transported split on which \(B_t\le(1-\delta)I\) or \(B_t^{-1}\le(1-\delta)I\), geometric series in the appropriate direction give a \(1/\delta\) bound on that split. The actual gauge integral still needs an estimate for split leakage or an inverse-free source/Pfaffian factorization that remains valid on the singular pivot set.
