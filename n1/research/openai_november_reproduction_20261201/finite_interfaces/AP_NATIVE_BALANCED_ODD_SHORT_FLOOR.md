# A native contact-completed odd mark with a uniform separated short-clock floor

Use the original potential-centered positive physical AP transfer of the [exact source theorem, §§2–6](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f368a97fba6afa57ba472e898fe71144a4a1aa5d/n1/research/cliff40_20261126/15/b08_running_domain/signal/sources/source_transfer_theorem.md). Write \(T=F K F,\ F=(vF_\kappa)^{1/2}\) where \(v\) is the positive spatial scalar gauge weight, \(F_\kappa\) the complete positive Gaussian Majorana matter density, and \(K\) the original Wilson gauge convolution acting trivially on fermion Fock space. All operators below preserve the physical Gauss-invariant space; all traces are on that space, with \(Z=\operatorname{Tr}T^N\) the original signed vacuum. Take the bare mass in a fixed compact part of the transfer's open hopping interval \(0<\kappa<1/6\), including the fixed strict subpole strips for sufficiently large \(N\).

At a fixed spatial site and spin row, put \(p_j=c_j+c_j^\dagger\) for the three adjoint colors and \(U=i p_1 p_2 p_3\). This constant Fock multiplication mark is a Hermitian odd involution; it is Gauss invariant because the three color generators transform by a real orthogonal matrix of determinant one. It commutes with \(K\). Define the actual potential-centered slice mark
\[
 D=F^{-1}UF,\qquad A=(D+D^\dagger)/2 .
\]
This is a new Hermitian odd source in the original theory; it is not an identification with the preassigned magnetic clover–gluino source, or with the undressed onsite blade in the potential-centered representation. The scalar gauge factor \(v\) cancels from \(D\); the exact AP gauge and sea remain in \(T\). The factorization gives three exact identities:
\[
 D^2=I,\quad D^\dagger T=TD,\quad D^\dagger T D=T .
\]
Here the multiplication inverse \(F^{-1}\) is bounded at each fixed finite cutoff (by compactness and strict positivity); no inverse, positive spectral floor, or logarithm of \(T\) is used. The volume-intensive bound needed on \(D\) comes from finite-degree conjugation, not from bounding either full Fock factor.

## Short-clock floor without a logarithmic transfer estimate

Put \(X=T^{1/2}D T^{(N-1)/2}\), \(Y=T^{1/2}A T^{(N-1)/2}\), and \(C_A(j)=Z^{-1}\operatorname{Tr}(T^{N-j}A T^j A)\). They have \(\|X\|_{\rm HS}^2=Z\), \(\|Y\|_{\rm HS}^2=Z C_A(1)\). The original two-arc pairing gives
\[
 \langle X,Y\rangle_{\rm HS}
 =\operatorname{Tr}T^N DA
 =\tfrac12\operatorname{Tr}T^N(I+DD^\dagger)\ \ge Z/2 .
\]
Traces here are well-defined by the usual Hölder assignment, or by spectral cut of \(T\) followed by trace norm convergence. Consequently
\[
 C_A(1)\ge\tfrac14 .
\]
The source theorem's one-particle Majorana Bogoliubov bounds (13)–(16) imply \(\|D\|\le M\) independently of volume or \(\beta\), since it is the product of three half-conjugated Clifford generators, each a bounded linear canonical operator. Thus \(C_A(0)\le M^2\). Positive spectral expansion gives log convexity of the native symmetric clocks up to \(N\) (any zero-transfer mass is present only at the endpoints, and does not invalidate the integer log-convex inequalities). It follows that
\[
 C_A(j)\ge C_A(1)^j/C_A(0)^{j-1}\ \ge 4^{-j}M^{-2(j-1)}
 \qquad (1\le j<N).
\]
In particular this is a uniformly nonzero true separated signal at every fixed admissible \(j\), and a polynomial floor at \(j=O(\log N)\). Kernel exclusion, finite relative entropy, a finite energy commutator, and a comparison to a flat seam are all unnecessary.

## Actual spatial source and original coherent realization

This bounded mark is admissible as an exponentially localized equal-time coherent source, not a nonlocal use of a transfer inverse. To see this, use the exact ultralocal CAR frame of [the canonical multipoint construction](AP_NATIVE_CANONICAL_MULTIPOINT_CONTACTS.md). Write \(G=F_\kappa^{1/2}\), \(b=B/(2\kappa)\), \(d(f)=(2\kappa)^{-1/2}G^{-1}c(b^{1/2}f)G\). For each \(j\), \(X_j=G^{-1}p_jG\) is a linear canonical operator. Its coefficients in the \(d,d^\dagger\) frame are uniquely its scalar anticommutators with the frame generators. For a coordinate row \(f\) these are, respectively,
\[
 \begin{aligned}
 \{X_j,d(f)\}
 &= (2\kappa)^{-1/2}\{p_j,c(b^{1/2}f)\},\\
 \{X_j,d^\dagger(f)\}
 &= (2\kappa)^{-1/2}\{p_j,F_\kappa c^\dagger(b^{1/2}f)F_\kappa^{-1}\}.
 \end{aligned}
\]
The common conjugations can be removed on the right because both anticommutators are scalars. The second coefficient uses the full native one-particle matrix \(S\) of source theorem (13), including its pairing triangular factors. Its blocks are finite products of finite-range matrices and \(b,b^{-1}\). The uniform expansion of \(b^{\pm1/2}\) and \(b^{-1}\) in covariant spatial shifts, with ratio bounded away from one on the compact hopping interval, gives exponentially small operator-norm truncation error through range \(O(R)\); products telescope. The same representation works for \(X_j^\dagger\). The completed mark \(A=\operatorname{Re}(i X_1X_2X_3)\) (Hermitian part) is therefore an invariant polynomial of fixed fermion degree in exponentially local covariant rows. Spherical coefficient tails here require no bound on the full many-body logarithm of \(T\). Gauge-site and spin/color dimensions are fixed; polynomial growth of spatial balls plus exponential row errors gives a uniform \(\ell^1\) coefficient bound over sites, or one may use the weaker polynomial-volume bound.

At each time use the actual operator order, reorder in \(d,d^\dagger\) with exact CAR contraction constants for the dressed rows, and then apply source theorem (8)–(9) to the resulting antinormal word in \(a,a^\dagger\). This gives exact original Grassmann-slice representatives of degrees three and (if contractions appear) one, with their own coincident terms and oriented signs. Truncations preserve covariance, the same odd grading, and the gauge-invariant triple by using identical covariant maps for all three colors. The trace norm source errors are exponentially small in \(R\) by native Hölder. This construction adds neither a canonical replacement for the desired magnetogluino nor disconnected external fields.

## Strict-strip consequence

For this odd source a pair of separated marks has at most six Grassmann slots and at least one line joining the two distinct slices in every completed matching, since each source monomial is odd. The degree-uniform [original signed all-period matching](../majorana_elimination/all_period_subpole_conditional_boxes.md) therefore bounds \(C_A(\lfloor N/3\rfloor)\le C N^q e^{-cN/\beta}\) at each fixed strict subpole margin. One can first truncate each row at \(R=\lceil c_0N/\beta\rceil\), so the uniform spatial operator error is at most \(C e^{-c_1 N/\beta}\); all remaining coefficients stay within the same slice and polynomial coefficient count and norm. This uses no condition on paths shorter than temporal separation, because the endpoints of the Grassmann slots remain on the two marked time slices. The exact short floor thus coexists with the full macroscopic screening. In particular the [short-clock negative cone](AP_NATIVE_SHORT_CLOCK_NEGATIVE_CONE.md) applies to this specific original contact-completed mark with an actual constant short floor rather than a hypothesized one: for fixed \(j,h\), the normalized O(1/N) candidate contrast is negative of order at least \(N/\beta\). This is a genuine benchmark for the native positive-transfer X3 discriminator. Its low gap test outside the donor strip, the corresponding estimate for a prescribed clover/current, and the mass tuning required for an interacting physical continuum hierarchy are all separate.

[Exact replay and nonnormal paired-transfer controls](check_ap_native_balanced_odd_short_floor.mjs).
