# Native short-clock lower test by local log-transfer energy

Keep the original AP transfer \(T\), signed thermal normalizer \(Z_N=\operatorname{Tr}_{\rm phys}T^N\), gauge projection, coherent completion, and both original arcs. Write \(S=T/\|T\|\), \(\rho=S^N/\operatorname{Tr}S^N\), and \(H=-\log S\) in **lattice units**, not physical energy units. For a Hermitian odd completed mark \(A\), put \(C(j)=\operatorname{Tr}(S^{N-j}A S^j A)/\operatorname{Tr}S^N\). Every trace is on the physical space. Suppose \(C(0)>0\), and that zero-transfer output from the support of \(\rho\) has zero \(A\)-weight; otherwise the log-energy test below has infinite cost and positive clocks still drop that output. For a real clover source \(A\) all position/path coefficients and the Majorana seam stay fixed.

Let \(\Xi_A=\tfrac12\operatorname{Tr}\rho[A,[H,A]]\), understood initially on spectral cuts and ultimately by the nonnegative paired formula below. Then
\[
 \boxed{C(j)\ge C(0)\exp[-j\,\Xi_A/C(0)]\quad (0<j<N).}
\]
In an \(S\)-eigenbasis, the probability weights of the **oriented** list of gaps \(E_i-E_k\) are \(\rho_k|A_{ik}|^2/C(0)\). The spectral expectation of each exponential is \(C(j)/C(0)\). Thermal detailed balance and Hermiticity give absolute control of the negative first moment, at most \(C(0)/(eN)\) before probability normalization: pair each upward gap \(g>0\) with the corresponding \(e^{-Ng}\) times weight, and use \(g e^{-Ng}\le 1/(eN)\). The signed mean is exactly \(\Xi_A/C(0)\), so Jensen applies when \(\Xi_A<\infty\). This proof does not choose a preferred thermal arc and does not replace the contact by the naive coincident Berezin insertion.

For an actual gauge-invariant unit Hermitian canonical blade \(U\) of [the completed Clifford algebra](AP_NATIVE_CANONICAL_MULTIPOINT_CONTACTS.md), \(U^2=I\), \(C(0)=1\) and
\[
 C(j)=\operatorname{Tr}\rho^{1-j/N}(U\rho U)^{j/N},
 \qquad N\Xi_U=D(\rho\Vert U\rho U).
\]
The support condition becomes preservation of the support by \(U\), and the extended entropy is otherwise infinite. This identity follows from \(\log\rho=-NH-\log\operatorname{Tr}S^N\) and functional calculus under unitary conjugation. The scalar exponential lower test is therefore a certificate via the **local conjugation energy cost**, not a comparison between different masses or gauge ensembles. In particular a \(K\log N\) bound on the dimensionless \(\Xi_U\) implies an actual polynomial lower bound at any fixed disjoint integer clock. For the nonunitary clover at zero heat time, \(C(0)\ge c/\beta\) from [the true native contact floor](AP_NATIVE_ODD_CONTACT_DISSIPATION.md); an unnormalized bound \(\Xi_A\le C\), or more generally \(\Xi_A\le K\log N\,C(0)\), suffices for the same polynomial conclusion. The constant criterion must be an upper bound on the true signed **energy** expectation, not merely a bound on \(\|[T,A]\|\).

## Local sufficient input and alternative resolvent observable

A form bound \(UHU-H\preceq K_{\rm loc}\) on the physical support with \(\operatorname{Tr}\rho K_{\rm loc}\le C\log N\) is enough for the canonical blade; this does not require an operator-norm energy bound for the entire lattice. More generally, one possible local verification would be a decomposition of the *actual logarithmic transfer* into even local terms \(H=\sum_X h_X\) on a core with \(\sum_X e^{-\gamma d(X,x)}\|h_X\|\le J_N\), and the original completed \(A\) localized at \(x\) with approximations \(A_R\) supported within radius \(R\), \(\|A-A_R\|\le C e^{-2\gamma R}\). Carrier gauge factors must be included in each support and grading. If \(h_X\) commutes with approximants for disjoint supports, then \(\|[H,A]\|\le C'J_N\) by summing \([h_X,A-A_{d(X,x)-1}]\) or the elementary bound near \(x\). The absolutely convergent commutator, verified on the chosen core, extends boundedly. For unit blades \(\Xi_U\le C'J_N\), and for unnormalized marks \(\Xi_A\le \sqrt{C(0)}\,\|[H,A]\|\) by thermal Hilbert–Schmidt Cauchy. A sharper bound directly on the double-commutator form may instead use the contact scale \(C(0)\). This input refers to the logarithm of the native transfer, not the range of the Euclidean bare action. A finite-width action or finite-range \(b\) alone does not establish it.

The alternative is an exact positive resolvent integral in the same AP ensemble. Let \(L_t=(S+tI)^{-1}\) and
\[
 Q_t(A)=\operatorname{Tr}\rho\bigl(A L_t A-\tfrac12\{A^2,L_t\}\bigr).
\]
For every \(t>0\) this is nonnegative: for each unordered spectral pair \(a\ge b\) of \(S\), its contribution is \((a^N-b^N)(a-b)|A_{ab}|^2/[(a+t)(b+t)\operatorname{Tr}S^N]\). The log energy satisfies \(\Xi_A=\int_0^\infty Q_t(A)dt\) by the elementary divided difference of the logarithm and monotone summation, including infinity for transitions into the kernel. In particular, \(Q_t\) is decreasing and its tail from \(R>0\) to infinity is at most \(C(0)/R\), since \(a,b\in[0,1]\). Thus finite positive resolvent readings on an interval \([\epsilon,R]\) can be enclosed by monotone sums. The near-zero integral remains a required input. Neither the previous contact floor nor a finite lower-frequency cutoff or finite AP step proves it. A native \(Q_t(A)\) witness requires the same original trace and completed current, and cannot be estimated by taking a configuration-wise Wilson Pfaffian quotient.

## Consistency with strict-strip screening

Combining this short-clock criterion with native long-clock screening for the same clover implies the necessary bound \(\Xi_A/C(0)\gtrsim1/\beta\) in the strict strip (apply Jensen at \(j=\lfloor N/3\rfloor\) and the true contact floor). This lower bound is compatible with \(\Xi_A/C(0)=O(\log N)\). The short-clock sufficient bound therefore does not imply an interacting macroscopic odd mode and, were it verified, it could be used as the polynomial floor in [the neighboring-clock negative cone](AP_NATIVE_SHORT_CLOCK_NEGATIVE_CONE.md). No local log-transfer decomposition, finite near-zero resolvent budget, native polynomial separated floor, tuned history, or score change is claimed.

[Exact finite paired symmetrization and weighted overlap replay](check_ap_native_odd_log_energy_floor.mjs).
