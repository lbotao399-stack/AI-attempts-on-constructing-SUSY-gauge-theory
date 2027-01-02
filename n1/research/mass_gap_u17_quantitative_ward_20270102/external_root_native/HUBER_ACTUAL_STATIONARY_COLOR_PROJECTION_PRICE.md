# Exact positive price of actual stationary color projection

The current explicit measured chronology projects the original stored raw degree-one and degree-two coefficient tensors at each **fixed actual geometric root/path/derivative label**, before generating the stationary graph bank. This is the normalized adjoint SO(3) projection implemented by `actualRawGraphColorProjectFirstJan02`, `actualRawGraphColorProjectSecondJan02` in ActualCorrectedStationaryColorProjectionJan02. The new held-read adapter must (and now does) use the projected first/second tensors, not the old raw tensors. We need the induced entrywise positive l1 bound: orthogonal projection has l2 norm one but need not have l1 norm one.

For degree one let e_{abc} be the Levi-Civita vector in the three-color tensor product. Its support contains six coordinates of absolute value one. The projection kernel is e_a e_b/6 in flattened indices. For each input column the absolute column sum is |e_b|, so the l1 induced norm is exactly 1.

For degree two write the actual three invariant pairing vectors
A=δ_ab δ_cd, B=δ_ac δ_bd, C=δ_ad δ_bc. Each has support 9, and each two meet precisely at the 3 all-equal tuples, where all three meet. Thus the flattened domain of 81 color tuples consists of three all-equal coordinates; 6 coordinates for each of the three single-pairing patterns; and 60 coordinates with no pairing. The Gram is 6I+3J with inverse I/6−J/30 (exactly the native definition).

For a column whose pattern is a single pairing, its three contraction weights after the inverse Gram are 2/15,−1/30,−1/30. At a row of the same single pairing (6 rows) the entry is 2/15, at each different pairing (12 rows) it is −1/30, and at an all-equal row (3 rows) it is 1/15. Consequently its absolute column sum is
\[
6(2/15)+12(1/30)+3(1/15)=7/5.
\]
For an all-equal column the weights are (1/15,1/15,1/15) and the absolute column sum is
\[
18(1/15)+3(1/5)=9/5.
\]
A no-pairing column is zero. Therefore the degree-two **exact induced l1 norm is 9/5**, attained on any single all-equal input coordinate. By symmetry of the matrix, the same l-infinity norm holds.

The spatial/lift weight in the actual positive bank is independent of these color coordinates. Thus for each fixed actual ordered geometric tensor label, its color-summed positive coefficient price is bounded by 9/5 times the unprojected color-summed absolute price (1 for degree one). This holds for complex tensors by the triangle inequality, and can be summed over the original true weighted path/row/column measure. It does not apply to a color-specific preprojection bound WITHOUT summing the other color indices; a color entry after projection can be produced by any of the original contracted color entries.

The actual subsequent physical graph evaluation uses the complete projected coefficient, actual based curvature loops and endpoint transporter, one AP chart ratio, finite original signed/spin/reality channel. Its entry envelope must be built from the **projected** tensor—as current ActualCorrectedMeasuredGraphPathEnvelopeJan02 does. The 9/5 cost is incurred once in the measured coefficient recurrence **at projection**, never again for a later read isomorphism, evaluation of the same tensor in a different selected chart, or per repeated use of a fixed positive price. If the complete actual measured tensor is proven gauge-invariant at the fixed rooted geometric label (rather than only after a full aggregate), the projector fixes it and no loss occurs. In an original before-L recurrence with a genuine available contraction margin, this finite factor can be absorbed by selecting the original allowed L before the fresh fit; if the margin is already fixed, verify (9/5) times the actual coefficient is still within the originally allowed budget, not retroactively adjust the fit. A recurrence without strict contraction cannot absorb a repeated factor merely because it is finite.

No all-depth weighted source or score is claimed. This exact local cap is for the actual normalized projected tensor and does not replace the actual complete measured stationary row/column estimate.

## Exact no-loss criterion on the actual measured raw rows

The current actual `measuredFirst` is the first derivative at B=0 of the complete **signed** `actualExplicitStationaryGraphSource T prior none B`. Its `measuredSecond` is the ordered half Hessian of the same actual source with `firstState T prior`. Neither is a free coefficient array. A constant color rotation R=Ad(h) acts on the real potential by the same orthogonal R on every link. It acts on the whole output color block by conjugation. On a genuine admitted stationary germ, the centered root/tree constraint is invariant under constant color conjugation; if the literal T.X0/T.W0 stationary source is the unique actual normalized minimizer of a gauge-invariant objective, the conjugated minimizer is the normalized minimizer for the conjugated B. This gives local source equivariance, not just equivariance of an ideal flat field.

On those germs, the explicit incoming/outgoing graph (already with the exact invariant projection), the smooth transport/projection banks and the actual compression residual/inverse are equivariant labelwise: a raw SU2 transport conjugates, its adjoint acts via R, every internal color matrix product contracts the paired R factors, the signed axis/reality channels commute with real R, and the matched raw-minus-flat correction conjugates because the scalar flat transporter is color invariant. The complete signed sum obeys graph covariance whenever its definition is the actual convergent signed bank (or the same finite genuine kept expression). For the full countable source use actual local normal convergence of the coefficients; no termwise derivative of a totalized nonconvergent sum.

Let A(B) be this actual signed output block for fixed i,j and each given stage. In the stationary weak germ,
\[
 A(RB)=RA(B)R^T.
\]
Differentiating at zero yields
\[
 DA(0)[RB]=RDA(0)[B]R^T,
\qquad
 D^2A(0)[RB,RC]=RD^2A(0)[B,C]R^T.
\]
The spatial link arguments are fixed, since the constant color rotation does not change a link, root, direction, sign channel, or AP seam. In the physical basis at fixed ordered geometry, write each derivative tensor with two output color indices and one/two input color indices. Expanding R on the input vectors and using orthogonality shows exactly invariance of the three/four-index tensor under R on **all** its indices. Thus the actual raw measuredFirst and measuredSecond tensors are fixed by the normalized projectors. This argument applies separately to the second source with the actual firstState, because the firstState graph evaluator already projects its coefficient and hence is equivariant without assuming first raw invariance.

This eliminates the 9/5 loss only after the actual source covariance at the literal stationary template and actual signed analytic convergence have been supplied. The old global gauge invariance of the action or a partially selected numerical tensor is not such a supplier. Until those receipts, retain the exact 9/5 positive price above; do not silently replace the new projected raw source with the unprojected one in a read or coefficient bank.
