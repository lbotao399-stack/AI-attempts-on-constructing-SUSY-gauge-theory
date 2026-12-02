# Localize the two-shell gap to good cells and keep bad fields exactly

Use the [actual two-shell fluctuation](ACTUAL_TWO_SHELL_RELATIVE_TRANSPORT_GAP.md) at fixed complete gauge/tag history. A final ratio-nine cell is good if every intermediate transport used by its own second average matches its original fine reference in adjoint norm to within \(1/8\). The block support and the two-step covariance \(c_9\) are site-diagonal in the final-cell labels, even when good and bad cells touch. The classification depends on the fixed gauge history, not on the bare mass. Let \(G\) be the union of fine sites in good final cells and \(B\) its complement. Write \(A=32\cdot9^4\) and \(\eta=1/(4A)\). The cellwise proof yields the form estimate
\[
 \Re L_2\succeq mI+\eta P_G .
\]
In fact use only the internal edges when proving the Poincaré bound on each good cell, and drop the nonnegative remaining Wilson energy and bad-cell lift. Hence the actual compression \(A_G=(L_2)_{GG}\) satisfies \(\Re A_G\ge(m+\eta)I\). Work for example on \(|m|\le\eta/2\). This is a small signed interval; no fixed negative endpoint is inferred.

The good Gaussian can therefore be eliminated at every complete history, **without** requiring \(L_2^{-1}\) or dividing by the Pfaffian of the full fluctuation. Order the projected variables and sources consistently with the original charge form, which commutes with the site projection. The exact remaining skew block is \(C_B S_B\), where
\[
S_B=(L_2)_{BB}-(L_2)_{BG}A_G^{-1}(L_2)_{GB}.
\]
The good Pfaffian is strictly positive in the inherited orientation: interpolate \(A_G\) to \(I_G\) within real charge-compatible accretive matrices. With kept bad and retained fields left unintegrated this is a polynomial Gaussian elimination; the full source contact, linear-source transport and bad-field Pfaffian are not replaced. \(S_B\) can be singular. A repaired approximation must not drop its integral.

The finite two-shell operator has fixed stencil width: the only nonlocal part links sites in the same ratio-nine cell. Its operator row sums, and those of \(A_G\), have fixed bounds independent of the number or geometry of bad cells. Conjugating \(A_G\) by \(e^{\alpha f}\) for a 1-Lipschitz site function changes it in operator norm by at most \(C(e^{\alpha R}-1)\), for fixed stencil width \(R\), also across the thermal seam. Choose this at most \(\eta/4\). Then the transmitted term in \(S_B\) between two bad regions has the exponential matrix bound in their distance (after enlarging by the fixed stencil):
\[
 \|P_X(L_2)_{BG} A_G^{-1}(L_2)_{GB}P_Y\|
 \le C_\eta e^{-\alpha\,\mathrm{dist}(X,Y)} .
\]
Direct interactions from \((L_2)_{BB}\) retain their original stencil. At fixed matching history only the diagonal Wilson mass varies. Thus the exact mass response of the remaining block is
\[
 \partial_m S_B= I_B+(L_2)_{BG}A_G^{-2}(L_2)_{GB}.
\]
The same conjugated inverse proves exponential locality of the transmitted derivative, using the square of the inverse norm. The field/source derivative of the eliminated determinant or of the matching geometry should not be identified with this block derivative.

This isolates a nonperturbative task on the actual generated history: estimate the joint signed contribution of the remaining bad cells along the trajectory with their source jets, after weighting the event probability in the original gauge/tag law. The proof supplies locality through the good set without asserting sign, inverse, small activity or cheap repair on the bad set. It works at two shells with this admissible interval, not automatically at every subsequent depth.

## An explicitly stronger local chart on the complete bare cap

One may instead call a cell good only when there are anchored fine and intermediate frames in which all intra-cell fine links and all intermediate links used in its second average are within adjoint distance \(\epsilon\le1/1500\) of identity, in the common nested color frame. Choose the AP seam on cell boundaries, or use the equivalent unitary trivialization in a nonwrapping cell. At flat data \(Q\) is the normalized ratio-nine cell average, the lift is one quarter of the constant-sector projector, and the open fine kinetic inequality on its orthogonal complement is \(2\sin^2(\pi/18)\). Across cells the Wilson kinetic boundary terms are nonnegative and need no small-link assumption.

Path telescoping gives \(\|Q_i-Q_{i,0}\|\le4\epsilon\) and \(\|Q-Q_0\|\le8\epsilon\); thus \(\|c_9-(4/9)I\|\le8\epsilon/9\) and \(\|c_9^{-1}-(9/4)I\|\le6\epsilon\). The kinetic form in each good cell changes by at most \(8\epsilon\) and the lift by at most \(6\epsilon\). For \(|m|\le1/2592\),
\[
 \Re (L_2)_{GG}\ \succeq\
 \big(2\sin^2(\pi/18)-1/2592-14\epsilon\big)I_G
 \ \succeq\ 0.0505\, I_G.
\]
The product average has each endpoint coefficient of operator norm at most \(1/81\). Hence the lift row and column sums of norms are at most \(1/3\), and its temporal span is at most eight fine steps. With periodic fine-time distance and \(\alpha=0.008\), the norm of the conjugation error is at most \(2(e^\alpha-1)+(e^{8\alpha}-1)/3<0.039\), also after compression. This gives fine-time exponential control at rate \(0.008\) for a direct contact transmitted through these good cells, and for its mass derivative by the weighted squared inverse. Constants refer to this stringent common local chart; they give no estimate on the probability that an actual history has it, or on the signed contribution of uneliminated fields. In particular separate flatness of the fine and intermediate curvatures does not suffice.
