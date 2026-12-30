# Exact theta covariance of the cubic Schur diagnostic

27 December 2026 UTC. Research-only corollary of the now integrated global axial theorem #1001 (actual main f79a29a1d0117b07c5d21c05f81226b2777aaa96; proof b922d0e8648e0b8bcf192ac216f6b739d976fb5d, Theorems 1–3), under the same completed-source phase prescription and physical profile assumptions. No nonzero coefficient asserted.

Let b, t, u be the source vectors for the raw or fixed continued B, cubic T, and localized Q_-O in the same reference scheme. Take their **integer label charges** q_b=q_u=-1 and q_t=+3; exact discrete Z4 agrees. For raw finite integer-charge centered rows this is literal charge; for completed rows use the phase-rotated prescription (7) of the global anomaly theorem, not unrotated integer-mixed counterterms. Contact conventions and scale must be fixed in the same way in all products.

Write
$$
 D_\vartheta=\operatorname{diag}(e^{i q_b\vartheta/4},e^{i q_t\vartheta/4}),
\quad
 G_{ij}=\langle i,j\rangle,\quad v_i=\langle i,u\rangle.
$$
Antilinear reflection exchanges chirality. Theorem 3(8) gives exactly
$$
 G_\vartheta=D_\vartheta^\dagger G_0D_\vartheta,\qquad
 v_\vartheta=e^{iq_u\vartheta/4}D_\vartheta^\dagger v_0.
$$
If Gram is invertible on the chosen quotient, c_\vartheta=G_\vartheta^{-1}v_\vartheta equals
$$
 c_\vartheta=e^{iq_u\vartheta/4}D_\vartheta^{-1}c_0,
\qquad
 (c_B(\vartheta),c_T(\vartheta))=(c_B(0),e^{-i\vartheta}c_T(0)).
$$
The normalized Gram Schur denominator
$$
 S=G_{TT}-G_{TB}G_{BB}^{-1}G_{BT}
$$
is therefore independent of theta and its positivity is unchanged. The numerator 
$$
 N=v_T-G_{TB}G_{BB}^{-1}v_B
$$
has exactly the factor e^{-i theta}. The same holds with a multi-row integer-charge-preserving B subspace, using the full block conjugation. On the literal finite pure-charge rows this follows directly from the index selection: N's two terms both live in nu=-4 contributions, whereas S is charge neutral. The completed version uses the counterterm phases, because its raw microscopic rows may include several allowed integer charges.

This provides a necessary exact phase and sign check for a numerical Gram extraction: changing theta cannot change |c_T| or turn a vanishing residual into a nonvanishing one in the corresponding rotated scheme. A failure of the expected phase identifies mixed source normalization, omitted contact phases or a chirality sign error, not a new dynamical correction. In the matched descendant scheme the earlier exact operator chain still implies c_T=0 for every theta. The phase relation does not establish existence of a nonzero local charge-four expectation, separate continuum index-sector limits, a BPST contribution, or the unknown signed raw FD residual. No grade.

Exact companion `check_np_cubic_theta_Schur_dec27.py` passes 24 exact rational-complex phase/Gram assertions; opposite phase mutant rejected.
