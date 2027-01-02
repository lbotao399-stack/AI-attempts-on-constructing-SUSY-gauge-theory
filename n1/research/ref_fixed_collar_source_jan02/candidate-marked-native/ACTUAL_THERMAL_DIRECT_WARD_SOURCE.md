# A direct thermal Schwinger–Dyson bridge without summing rank sectors

Source-level strengthening of the preceding #3125 all-rank finite
heat deduction. This time the original native pairWave annihilator
identity replaces the entire spectral subset expansion at the
operator level. Only the scalar pressure comparison uses a paired
eigenbasis. No determinant inverse, physical gap, new gauge law or
score.

Let J=C be the actual native unitary skew pairing and H the
Hermitian Wilson regulator with H J=J cc H. Put A=exp(2T H),
which is positive definite, and N=(I+A)^{-1}, P=A N=N A.
The only inverse is positive I+A; its operator inverse norm ≤1.
The native grow and pair_cov give
    v_T=quant(exp(T H)) pairWave(J)=pairWave(A J).
Indeed exp(T H) J=J exp(T H)^T by the exact intertwiner,
so exp(T H) J exp(T H)^T=exp(2T H) J.
The matrix A J is skew. The native Fock.Pairs.pull proves
    d_i v_T = Σ_j (A J)_ij c_j v_T.
No projectors on a filled line or rank restriction are needed.

Fix the actual reference filled(Q,J), Q=tickA. For any exterior
insertion X, evaluated before the last operator, define the column
ell_i=<filled(Q,J),X (d_i+Σ_j J_ij c_j) v_T>.
Let d_i-read and j_i-read be the two terms separately. The previous
identity says d=A j and ell=(I+A)j, hence
    P ell=d, (I-P)ell=j
exactly. This is precisely the conclusion of
Cutoff.Transition.split_right, now true for the thermal matrix P
which is not an idempotent. In that source, the subsequent
source_equation proof uses only this right split and the left
reference facts band_left/zero, Q^2=Q, and Q J=J Q^T. Its algebra
does not need P idempotent. Therefore the same source equation
holds:
   overlapPair(Q,P) ell(x gen)=
        ((1-Q)-Q) J ell(deriv x).
Multiplying only by J^dagger and ((1-Q)-Q) gives the exact
thermal finite Schwinger-Dyson identity, using Q's involution,
not any overlap inversion. The matrix K D=J^dagger[(1-Q)-P]
is skew, because P J=J P^T (functional calculus on A) and
the reference pair intertwiner. Native source congruence
W=-i singleBridge is exactly the one in #3125.
Cutoff.Derivative.change_gaussian applies to the same thermal
linear functional and arbitrary exterior insertion, and gives
    L_T(x)=berezinOn(gaussian(C_target D_T) x)*L_T(top).
As before D_T=(I+(2Q-1)tanh(T H))/2 in the native basis, then
converted by the same source similarity. No differentiation with
respect to a singular physical covariance appears.

For the fixed top coefficient, #3125 Transition.top_state says
that adjoint action of the all-generator top on the reference
filled(Q,J) is c pairWave(J). The constant c depends on the
same reference and source substitution, not on the thermal ket.
Thus
    L_T(top)=bar(c) <pairWave(J),pairWave(AJ)>.
At the reference state filled(Q,J), the corresponding inner
product is exactly1 by the actual paired_sea and paired_inner.
The original top_reference theorem evaluates the reference
normalizer as 1/massIntegral. Consequently
    L_T(top)=A_T/massIntegral,
    A_T=<pairWave(J),pairWave(AJ)>.
Evaluate this scalar in any paired orthonormal spectral basis
of H: each pair block contributes (1+e^{2T lambda_i}), yielding
exactly the same pressure factor of the previous finite heat
proof. The source row identity itself did not require choosing
or summing all 2^(d/2) occupancy subsets. The complete scalar
A_T remains gauge dependent and exact.

This derivation can turn the lengthy combinatorial Gaussian mixture
formalization into the existing native pair_pull plus the original
right split and source_equation proof, with a scalar paired spectral
identity remaining. The same arbitrary x accepts the real onsite
mass and all ordered marks, so the physical local log and pressure
are unchanged. This is a source-level proof of the finite heat
bridge using the actual #3125 theorem interfaces, not a strict
new replay and not the full interacting mass shooting or selected
continuum comparison.
