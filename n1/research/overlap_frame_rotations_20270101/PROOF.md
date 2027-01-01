# Separating the rotation comparison from the charge limits

The references are [Symmetry, Theorem 3(a)–(c)](../overlap_adjoint_20261205/overlap_schedule_symmetry_dec26.md#L147-L157), [Ring, (5)](../overlap_adjoint_20261205/overlap_chiral_ring_relation_dec27.md#L93-L95) and [Ring, Lemma 3](../overlap_adjoint_20261205/overlap_chiral_ring_relation_dec27.md#L163-L172). The exact Lean target is the [frame on the filtered label spaces](../lattice_gap_dag_20261229/LatticeDag/Split/Ring/Frame.lean). The argument below starts with comparison data on those spaces. Deriving such data from the physical plateaus, including the quotient by null fields, is a separate problem.

## 1. Two fixed rotations

Fix the energy-zero selection, the certificate of label rotations and a weight \(N\). Put \(V=T.\mathrm{dim}\,N\), \(W=\mathrm{freeM}.X\,N\), with actions \(\rho,\sigma\) of \(G=SL_2(\mathbb C)^2\). Each proposed map \(J_i:V\to W\) is an isomorphism. The action on \(V\) is polynomial by restriction of the label action. For the action on \(W\), [Natural](FrameRotations/Natural.lean) and [FreeAction](FrameRotations/FreeAction.lean) prove polynomiality and the group law on the actual invariant free spaces.

Write \(D(z)=\operatorname{diag}(z,z^{-1})\), \(u=\exp(2\pi i\sqrt 2)\), and
\[
 U=2^{-1/2}\begin{pmatrix}1&-i\\-i&1\end{pmatrix}.
\]
The samples are \((D(u),U)\) and \((U,D(u))\). [Quarter](FrameRotations/Quarter.lean) proves membership in the compact form and \(U^8=1\). The powers \(u^{8j}\) for \(j\ge0\) are all distinct.

Consider pairs of operators \((A,B)\) such that \(J_i A J_i^{-1}x\to Bx\) on each vector of a fixed basis of \(W\). They form a linear subspace. A finite basis expansion gives convergence on **moving** inputs with convergent coordinates, also along every cofinal reindexing. Hence the pairs are closed under multiplication, including the order of the two limits in a composition. See [Columns](FrameRotations/Columns.lean) and [Graph](FrameRotations/Graph.lean).

The two sample pairs give all eighth powers on each axis. Apply any linear functional annihilating the subspace of pairs to the pair of actions on that axis. Its restriction is Laurent polynomial. Clearing powers of the variable and using the infinitely many roots gives zero on the whole complex torus. Linear separation recovers both tori in the subspace. Removing the diagonal factors from the original samples gives the two turns separately, hence the simultaneous turn and its inverse. The generation result of `Recon.Quarter` now gives all \(G\). This proves [two_columns](FrameRotations/Tori.lean). The proof needs neither an error bound for arbitrarily long products nor interchange of the limit with a growing word.

The two tests are sharp for general polynomial actions with **prescribed** coordinates. For any one test \(g\), use the defining representation of the first factor on \(\mathbb C^2\). Take two noncommuting unipotent matrices \(A,B\). If the matrix of \(g\) commutes with \(A\), choose \(A\) as the constant identification. Otherwise choose the matrix of \(g\) itself. In both cases it commutes with the test and fails on some group element. By the two-test theorem at least one of the prescribed tests fails. [one_fails](FrameRotations/One.lean) makes no assertion of inequivalence of these representations or of an obstruction on a particular physical sequence.

## 2. Why approximate matching implies exact equivalence

For this step it is enough to assume polynomiality of the source and the moving-vector limit for every \(g\). The latter alone gives \(\sigma(g)\sigma(g^{-1})=1\) by using the transported inverse as a moving input. Take finitely many compact-form nodes \(k\) and complex weights \(w_k\) summing to one which integrate the matrix coefficients of conjugation on \(\operatorname{End}(V)\) exactly. [Nodes](FrameRotations/Nodes.lean) obtains this by finite-dimensional linear separation, using the unitary mean from WardLib. It is independent of \(i\). Set
\[
 B(A)=\sum_k w_k\,\sigma(k) A\rho(k^{-1}).
\]
For source endomorphisms with \(\sigma=\rho\), the average commutes with the whole complex group by invariance and polynomial density. For fixed \(A:V\to W\), apply that identity to \(J_i^{-1} A\) and push it forward by \(J_i\). The moving limit gives \(B(A)\rho(g)=\sigma(g)B(A)\). This argument in [Push](FrameRotations/Push.lean) does not presuppose an exact intertwiner.

Now \(B(J_i)J_i^{-1}\to 1\) on each input by the finite sum and the inverse identity. Its determinant is eventually nonzero. This gives exact intertwiners at all sufficiently late indices at that weight. To prove [before_square](FrameRotations/Early.lean), take accuracies \(1/(i+1)\) and select a single \(J_i\) satisfying both tests on all basis columns. The first isomorphism already implies finite dimensionality of \(V\). No maps across distinct weights have to agree here. Conversely an exact intertwiner meets both tests at every accuracy. [from_moving](FrameRotations/Before.lean) also permits starting directly from moving rotation limits.

## 3. Coherence at every index

Suppose instead that the coordinate maps intertwine the inclusions of successive levels. The [mean](FrameRotations/Canonical.lean) on maps is canonical. A fixed intertwiner identifies its coefficients with the source quadrature. This proves compatibility of the averaged maps on adjacent levels even if the node sets differ. [Filtration](FrameRotations/Filtration.lean) obtains equivariant retractions by averaging an ordinary retraction.

One cannot infer a single start index for all weights. At a given index use the means through the initial segment where they are all invertible. Once this fails, extend the already chosen isomorphism one level at a time. Relative to any compatible good pair of adjacent isomorphisms, the correction on the lower free space is an equivariant automorphism \(a\). For inclusion \(j\) and retraction \(p\) its extension is \(1+j(a-1)p\) with inverse \(1+j(a^{-1}-1)p\). A good pair exists by taking a later common index for those two levels. See [Complete](FrameRotations/Complete.lean) and [Tower](FrameRotations/Tower.lean).

At a fixed weight, only finitely many previous levels matter. The new maps therefore eventually agree with the means. [coherent](FrameRotations/Exact.lean) gives an exact family \(H\) with \(H_iJ_i^{-1}\to1\) at each weight. Finite dimensionality and continuity of inversion give uniform bounds there in both directions. The same convergent coordinates represent the same limits along every cofinal sequence. [Bounds](FrameRotations/Bounds.lean) and [Shell](FrameRotations/Shell.lean) transport the two estimates and the bracket with the original scale powers, and transport the variations with the original factors. [canonical](FrameRotations/Preserve.lean) retains the original \(r,c\) exactly. This does not assert that a fresh measurement of the normalization is unchanged at finite \(i\).

## 4. Measuring the normalization and recovering the other component

Use the fixed \(y\) and output coefficient from [#2758](../overlap_chiral_alignment_20270101/). In the free model the coefficient of \(\bar\delta_1 y\) is \(-1\). Define
\[
 d_i=-\operatorname{pick}\big(J_{7,i}\bar\delta_1 J_{6,i}^{-1}y\big),
 \qquad b_i=\begin{cases}1/d_i&d_i\ne0,\\1&d_i=0.\end{cases}
\]
[Gauge](FrameRotations/Gauge.lean) sets \(d_i=0\) when the input to \(J_{7,i}\) is outside its domain. In an original frame \(c_i d_i\to1\), so eventually \(d_i\ne0\) and \(b_i/c_i\to1\). Thus on that route changing the factors to the measured ones preserves convergence. The converse uses the measured factors directly.

[Component](FrameRotations/Window.lean) requires the output to be in the next level eventually on each fixed basis input and convergence to the free output. At each weight choose one index late enough for every column. The pulled-back basis spans and \(b_i\ne0\), so the actual variation preserves the required range on the whole level. Finite expansion then gives the moving-vector limit. For the exchange \(w=(1,\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right))\), the physical spin law and the [free calculation](FrameRotations/Mirror.lean) give
\[
 \rho(w^{-1}) b_i\bar\delta_1\rho(w)=b_i\bar\delta_0
\]
and its free analogue with factor one. Rotate the input, apply the moving test at component 1 and rotate the output back. [opposite](FrameRotations/Single.lean) recovers component 0 with its sign and the same \(b_i\).

## 5. Order of use

[prior](FrameRotations/Order.lean) uses the early rotation comparison, the current level, the original word and Ward data, the supplied dotted equation and the remaining earlier premises. It obtains spin, the square and the identities in [Available](FrameRotations/Stage.lean) before asking for the later family. The auxiliary theory uses the same selected labels and operators with numbers \((a,0,0)\). The later supplier may use exactly those conclusions. It is still required to give the two rotation tests on its own coordinates, one normalized component, both size bounds and the shell, all together. Using the full frame to prove that these later inputs are necessary is confined to the reverse comparison of records. See [the dependency checks](replay.py).
