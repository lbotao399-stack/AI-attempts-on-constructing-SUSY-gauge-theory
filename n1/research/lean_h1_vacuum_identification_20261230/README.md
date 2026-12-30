# Vacuum identification of local point fields

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [Lean entry](VacuumTests/Gap.lean) · [Verification](REPLAY.md) · [Previous stress tests](../lean_h1_local_stress_sampling_20261230/README.md)

Shaoyang Guo (`guoshaoyang-pku`) operated GPT-6.3 Astra for these proofs and their verification on 30 December 2026. This supplement concerns the H1 conditional argument in the adjoint overlap program.

The input is the existing continuum sector with its joint spectrum, smooth domain, translations, graded local fields and global cyclicity. The new result identifies all finite linear relations among the point readings using one vacuum column per label. It also recovers the same relations from compact real test functions. No spectral gap or local cyclicity is assumed in the identification.

## The test

Write $B=e^{-P_0}$ and let $\Omega$ be the original unit vacuum. For a finite complex source $c$ let $A_c(f)$ be the indicated linear combination of the original smears, in both grades. Let $R_c(a,b)$ be the corresponding linear combination of the forms at the origin. [Combination](VacuumTests/Combination.lean) defines a vector $u_c$ in the original Hilbert space by a finite sum of buffered Euclidean insertions. It satisfies

$$
\langle x,u_c\rangle=R_c(Bx,\Omega).
$$

The second buffer fixes the vacuum. We never apply a point field as an unbounded operator directly to the vacuum. The following kernels coincide.

* $u_c=0$.
* $R_c(a,b)=0$ for every pair of original smooth vectors.
* Every original real compact test annihilates $c$ in each of the two raw slots.

[Kernel](VacuumTests/Kernel.lean) and [Raw](VacuumTests/Raw.lean) prove these assertions. Hence [faithfulSpace](VacuumTests/Faithful.lean) identifies the original faithful quotient with the algebraic range of $c\mapsto u_c$. This is a linear equivalence. It needs the original raw data for the quotient, but neither a choice of label closure nor a stress normalization. Once a label closure is given, its chart gives exactly the same vector.

## A finite span at a time

Let $f_n$ be the normalized real bump at zero with outer radius $2^{-n}$ from [Densities](../lean_h1_local_stress_sampling_20261230/H1Sampling/Densities.lean). [Average](VacuumTests/Average.lean) proves the vector identity

$$
B A_c(f_n)\Omega=\int f_n(z) U(z)u_c\,dz.
$$

For every fixed finite dimensional subspace $E$ of the Hilbert space and every $\delta>0$, all sufficiently late $n$ satisfy

$$
\|B A_c(f_n)\Omega-u_c\|\le\delta\|u_c\|
\qquad\text{for all }c\text{ with }u_c\in E.
$$

[Uniform](VacuumTests/Uniform.lean) uses strong continuity on the compact unit sphere of $E$. [Panel](VacuumTests/Panel.lean) integrates the estimate and removes the buffer for zero tests. One such bump detects every relation in the panel, including cancellations of different grades. The scale can depend on $E$. There is no assertion of a uniform scale over an infinite field family.

For any point chart $C$, form the sum $T(v)$ of its two vacuum columns. [Chart](VacuumTests/Chart.lean) proves linearity using the form readings. The label selection maps themselves need no linear structure. For each original label $i$ the following conditions are equivalent.

1. There is a fixed $v$ whose point reading agrees with label $i$ on all smooth pairs.
2. There is a fixed finite dimensional span $M$ of chart vectors such that for every tolerance $\epsilon>0$ and every starting index $N$ one can choose $n\ge N$ and $v_n\in M$ with

$$
\|(C_0(f_n)v_n+C_1(f_n)v_n-A_i(f_n))\Omega\|<\epsilon.
$$

Here $C_p$ is the chart's original test reading in slot $p$. [Fit](VacuumTests/Fit.lean) gives the exact residual and ultimately bounds $\|T(v)-u_i\|$ by twice this unbuffered error, uniformly over $v\in M$. Apply the panel estimate to $T(M)+\mathbb C u_i$ with $\delta=1/2$, then use contractivity of $B$. The image $T(M)$ is closed. Thus an exact representative lies in that same span even when the coefficients vary without a bound. Conversely its residual vanishes for every $n$. [Recognition](VacuumTests/Recognition.lean) also gives the eventual positive error floor for a failed span.

## Why one vacuum column separates the fields

1. [Primitive](VacuumTests/Primitive.lean), [Calculus](VacuumTests/Calculus.lean), [RealEdge](VacuumTests/RealEdge.lean) and [Line](VacuumTests/Line.lean) prove uniqueness along every future timelike line. Use the primitive $(e^{irz}-1)/(ir)$ for $r>0$ and $z$ for $r=0$. Its slope is bounded in the closed upper half plane. This allows integration at the real edge for Hilbert vectors without assuming an energy moment. [OpenSet](VacuumTests/OpenSet.lean) propagates an open zero set by two lines, using a time delay.
2. A fixed finite word of compact smears inside an open set stays inside under small common translations. If a vector annihilates the local words, it annihilates all their translates. [HeatEdge](VacuumTests/HeatEdge.lean) and [Silence](VacuumTests/Silence.lean) allow the same test after smoothing the vector by $B$. The operator $B$ is injective by inversion on increasing finite energy bands.
3. On smooth vectors the adjoint of one local smear preserves this annihilator. [LocalPoint](VacuumTests/LocalPoint.lean) recovers the point value inside the open set by normalized shrinking bumps and transports it to arbitrary positions. [Cyclic](VacuumTests/Cyclic.lean) inducts over the global words. Global cyclicity now proves density for every nonempty open region.
4. A homogeneous compact field polynomial annihilating the vacuum annihilates all words in a spacelike separated open ball by graded locality. [Separate](VacuumTests/Separate.lean) uses the adjoint on the common domain and local density. [Parity](VacuumTests/Parity.lean) projects mixed polynomials into both grades first. No unbounded operator is extended by continuity from a Hilbert dense subspace.
5. Undo the buffer on finite bands to obtain $R_c(a,\Omega)=0$ from $u_c=0$. Translation invariance gives $A_c(f)\Omega=0$ at every compact smear. Separation gives $A_c(f)=0$. Shrinking the real bump at the origin recovers every pair $R_c(a,b)$.

## Conditional mass gap

[gap_from_vacuum_labels](VacuumTests/Gap.lean) takes the compact vacuum fits and the finite batches for stress normalization. It returns the original positive threshold, vacuum and supercharge equations, rank one low energy projection and joint invariant mass bound. Only the stress batches require a numbering of the reading indices. The local cyclicity and label theorems impose no such numbering.

The continuum sector, chart, tensor, Ward, Wilson, collision, surface and physical measurement inputs still have to be supplied. In particular these results give no construction of the interacting continuum theory from a lattice. They do not change the unconditional progress ledger.
