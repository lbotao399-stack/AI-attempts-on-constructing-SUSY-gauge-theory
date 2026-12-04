# Polynomial exact refresh for the full native temporal-line conditional

Fix a stage of the native Wilson annealing path after temporal-tree gauge fixing, as in WARD_NATIVE_FOREST_BLOCK_REFRESH. Let \(\beta=4\log N\), and suppose \(s\in[0,1]\) is the dropped-face interpolation. The result applies to the exact gauge law at fixed exterior. All original undivided oriented AP Majorana Pfaffian and source-cofactor marks are applied unchanged to native samples. It does not sample the Pfaffian-weighted law and does not improve the established global stationary gap.

## Eight quaternion charts and locality

Except on Haar-null ties, assign \(q\in S^3\) to its maximal-absolute coordinate and its sign. The inverse map for each of the eight choices is \(F(y)=(\sigma e_a+\sum_{b\ne a}y_b e_b)/\sqrt{1+|y|^2}\), \(y\in[-1,1]^3\). Its induced metric is \(I/(1+|y|^2)-yy^t/(1+|y|^2)^2\), hence its volume Jacobian is \(J(y)=(1+|y|^2)^{-2}\). In each face \(\|DF\|_{\rm op}\le1\), and \(\|\nabla\log J\|=4|y|/(1+|y|^2)\le2\).

A spatial line has \(N\) variable links \(q_i\). Each variable appears in four spatial faces with fixed exterior staples and in the two neighboring temporal faces. Temporal-tree gauge fixing makes the latter an open chain plus the wrap edge (the seam links are fixed exterior when refreshing this block). Each varying occurrence costs at most the quaternion chord change in the real normalized trace, because multiplication by fixed unit quaternions and inversion are Euclidean isometries, and the real coordinate is 1-Lipschitz. This counts the boundary edge with the actual fixed seam multipliers. For \(N\ge3\), no spatial face contains two links of the same temporal line. The exact conditional density relative to independent uniform face-and-chart coordinates is therefore \(p(y)\propto \exp H(y)\), with \(H=\sum_i\log J(y_i)\) plus the Wilson real-trace terms. Wilson face coefficients lie in \([0,\beta]\), and telescope per occurrence, so within a fixed product of face charts,
\[
  |H(y)-H(y')|\le (6\beta+2)\sum_{i=1}^N |y_i-y_i'|.
\]
The seam singleton has six wrap faces and the same bound with \(N\) replaced by one.

## Exact continuous proposal with a discrete transfer computation

Subdivide each chart cube into \(K^3\) equal cubes. Let \(c(y_i)\) be its midpoint, retaining the face, and \(M=8K^3\). Take \(K=\lceil 2N(6\beta+2)\rceil\); the single-site midpoint error is at most \(\sqrt3/K\), so the all-site pointwise log error is less than one. Draw a midpoint word \(z\) from the exact finite Gibbs law with weights \(\exp H(z)\). Because the Jacobians/spatial staples are on-site and the retained temporal and wrap terms are pairwise, this weight factors as
\[
 \prod_{i=1}^N f_i(z_i)\prod_{i=1}^N g_i(z_i,z_{i+1}),\qquad z_{N+1}=z_1.
\]
The finite Gibbs sampler conditions first on \(z_1=b\). Backward messages for each \(b\) terminate at \(g_N(z_N,b)\) and cost \(O(NM^2)\); repeating for \(M\) choices gives the \(b\)-weights in \(O(NM^3)\) operations. After drawing \(b\), recompute only its messages and draw each subsequent \(z_i\) from the corresponding exact one-step categorical probabilities. The total memory can be \(O(NM+M^2)\) by retaining a single set of messages, with pair tables recomputed on demand or one at a time. Independent uniform chart coordinates in the chosen cells have density \(q(y)\propto\exp H(c(y))\), since all cells have the same flat-chart-base mass. Accept with
\[
 \exp(H(y)-H(c(y))-1).
\]
The accepted measure has exactly the intended \(e^{H(y)}\) density since the midpoint factors cancel. Pointwise acceptance is at least \(e^{-2}\), so expected attempts are at most \(e^2\), replacing previous \(\exp(2s\beta(4N+1))\) per-line bound by arithmetic work \(O(NM^3)\) per draw. The same construction with \(K=\lceil 2(6\beta+2)\rceil\) and an on-site weight handles the seam singleton.

The exact comparison uses an independent lazy uniform and enclosing arithmetic, not floating-point probabilities. If categorical cutpoints are enclosed to absolute width \(2^{-h}\), the unresolved probability after that precision is at most \(M2^{-h}\); for the final acceptance test it is at most \(2^{-h}\). For rational stage \(s\), computable exteriors, and the prescribed \(\beta\), simple enclosing arithmetic suffices. E.g. each original factor lies between \(e^{-O(\beta)}\) and \(e^{O(\beta)}\) (the Jacobian lies in \([1/16,1]\)), and a positive message of length \(N\) lies between \(e^{-O(N(\beta+1))}\) and \(M^N e^{O(N(\beta+1))}\). Add the corresponding polynomial guard bits before dividing. Exteriors must supply the requested precision. The arithmetic bound is for one exact line, not for a globally mixed endpoint draw; even this polynomial mesh is not practically small at \(N=36\).

## Mark estimates and limits

Per-block exactness permits global random-scan conditional resampling without any stationarity bias from transfer truncation. Its stationary spectrum is the spectrum of the native block operator already studied, so the earlier global surface-exponential refresh guarantee and the physical signed-mark variance bottleneck remain. This is a rigorous separation of local rejection cost from global mixing and oriented-signal cost. No reduced-chart or pure-gauge average stands in for the physical Ward sign.
