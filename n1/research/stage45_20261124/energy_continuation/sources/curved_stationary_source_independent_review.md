# Independent AI review of the stationary current continuation

24 November 2026, Pacific date. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, source agent.
Author of the reviewed notes: curved-step agent, the same AI system.
This is AI mathematical review, not external human refereeing or formal
verification.

Reviewed:
[curved_stationary_source_transport.md](../step/curved_stationary_source_transport.md)
and the repaired
[stationary_current_radius_obstruction.md](../step/stationary_current_radius_obstruction.md),
against input 8316bf4e302d1e3c734f433907e174c983628666.

**Decision:** accept the stated first-step centered-current energy mark,
exact complete source translation, and stationary-source-radius
obstruction. No complete physical Ward cancellation, all-source
order-\(g^2\) estimate, critical trajectory, C14, or C15 is inferred.

## 1. Complete source translation

The exact column identity
\(F_R^T\eta'=F_R^T\eta+g^{-1}S_*^T\zeta\) preserves every original
source. Expanding the complete skew contact gives the mixed term
\[
 -g^{-1}\eta^TF_RG_*C^{-1}S_*^T\zeta
\]
and the full current-current contact
\[
 -(2g^2)^{-1}\zeta^TS_*G_*C^{-1}S_*^T\zeta .
\]
The complete interaction shift acquires
\(-g^{-1}G_*C^{-1}S_*^T\zeta\). I checked those signs independently.
The scalar fine Pfaffian, retained Gaussian, and every exponential
coefficient remain.

The scalar stationary expansion correctly cancels only the sum of the
linear atoms. The even Hessian difference is retained as a full
quadratic primitive, or with its exact determinant if integrated.
It is not silently classified as an odd order-\(g\) correction.

## 2. Centered source and all guarded supports

The enlarged radius-five cell guard has exactly the conservative counts
\[
 81\cdot11^4=1185921,\qquad
 732\cdot11^4=10717212.
\]
The displayed support factor \(e^{2^{23}a}\) exceeds
\(e^{4a\cdot1185921}\).
The local current coefficient count \(1152\), incidence count, and
the finite centering and root margins fit below \(2^{40}\).

On a real compact link path, Duhamel differentiation keeps the full
unitary products and bounds the word difference by its original
link lengths. It introduces no exponential in a real principal
compact angle. On a non-GOOD guard, the term
\((\chi_e-1)A_e\) is controlled by the original nonzero guard
length and the complete bound \(\|A_e\|\le r_1/16\).
The root constants use the existing complete stationary composition,
including constant and remote mean atoms. Those remote supports do
not create extra integration coordinates.

The centered current is therefore bounded by a fixed constant times
the original Gaussian guard maximum, with its full \(1/g\) factor
canceled by the actual difference at \(v=g\phi\).
The estimate concerns the centered current only. The stationary
translation is kept separately and may require a background-dependent
source weight or a physical energy estimate.

## 3. Weak source reserve and quantitative radius

For the matrix \(2\kappa_S I\), the dimension bound in the denominator
\(16\cdot10717212\) gives trace at most \(\delta_0/8\).
The incidence denominator \(4096p\cdot1185921\) gives simultaneous
\(p\)-weighted row sum at most \(\delta_0/2048\).
The remaining \(\kappa_S\) condition pays its compact growth inside
the same integral. There is no extra cut charge at a remote source root.

The complete exponential and its marked derivative use respectively
the positive list sums \(te^t\) and \((t+t^2)e^t\).
After
\[
 t_Sz\le\kappa_S z^2/4+t_S^2/\kappa_S,
\]
the exact maxima of \(ze^{-\kappa_Sz^2/4}\) and
\(z^2e^{-\kappa_Sz^2/4}\) give equation (20).
The source-radius choice (21) implies
\(t_S\le\sqrt{\kappa_S}/4\); its second constraint makes the first
marked prefactor at most one quarter of the target.
The remaining factor is less than four. Both source marks fit the
claimed allowance with the displayed strictly positive radius.

## 4. Physical leading functional and parity

The source linear in the scalar fluctuation is already present at
order zero. Its exact even nilpotent Gaussian translation produces
the full degree-two source contact and shifts all odd scalar
insertions. The linear and cubic Gaussian identities in the proof
therefore prevent transferring the elementary-source parity
cancellation without a new calculation of the complete marked
physical expression. This limitation is correctly retained.

## 5. Actual finite-width stationary coefficient

The finite-width normalizer is retained in the exact coefficient
\(1-Z'(4/g^2)/Z(4/g^2)\).
Its gamma-density monotonicity argument gives the stated bound
\(3g^2/8\). With four kernels per cell, three colors, and
squared path-vector norm at most \(40^2\), the full Hessian error is
\[
 4\cdot3\cdot40^2\cdot(3/8)V_cg^2=7200V_cg^2.
\]
The same forcing and the positive Hessian gap yield the resolvent
estimate, including all \(732V_c\) coordinates.
I independently checked the integer
\(445354374485046067200\) and the nonlinear odd analytic remainder
argument producing the actual \(2t_cg^{-1/4}/119\) lower bound.

I requested one repair during review: the linear axial calculation
does not by itself justify a nonlinear single-plane assumption.
The repaired equation (18) retains all six actual curvature planes.
Its exact Clifford identity is
\[
 \left\|\sum_{\rho<\sigma}F_{\rho\sigma}^3
             \gamma^{\rho\sigma}\gamma_\mu\right\|_{\rm HS}^2
       =4\sum_{\rho<\sigma}|F_{\rho\sigma}^3|^2.
\]
The full operator norm is at least half the Hilbert--Schmidt norm,
so it is at least \(|F_{12}^3|\), without omitting any other plane
or color. I verified that repair in the final notes.

This proves failure of the specified unintegrated fixed-radius
source ball on one actual compatible volume. It is not failure of
the normalized physical source average.

## 6. Executed finite replay and scope

Executed successfully:
\[
 \texttt{python3 -I -B n1/research/stage45\_20261124/energy\_continuation/step/verify\_curved\_source\_transport.py}.
\]
The replay checks the complete source/contact algebra, even nilpotent
Gaussian shift, exact axial coefficients and finite-width integer,
and all 144 Clifford trace pairs. The full-coordinate stationarity
input remains the separately pinned PR71 analytical result, not a
conclusion drawn from the small rational solve.

The independent reference-terminal energy bound is compatible with
this obstruction because it estimates a normalized compact integral.
It still requires the exact original fine-current dictionary before
application to that current. No criterion status is changed by this review.
