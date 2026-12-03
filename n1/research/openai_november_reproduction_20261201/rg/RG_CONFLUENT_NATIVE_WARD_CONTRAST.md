# Reduce two-depth Ward comparison to one confluent mark

At the first depth use the original signed rows and solve \(s_1=-R_1c_1+y_1\tau_1\), \(D_1=\det(c_1,\tau_1)\ne0\). Transport all three columns by the same declared row comparison \(L\), undoing any explicit admissible source reparametrization first. For \(\Delta x=x_2-Lx_1\), retain only the combined source
\[
 E=\Delta s+R_1\Delta c-y_1\Delta\tau=s_2+R_1c_2-y_1\tau_2.
\]
With \(D_2=\det(c_2,\tau_2)\ne0\), it obeys \(R_2-R_1=\det(\tau_2,E)/D_2\). Thus once the depth-one calibrations are certified, the depth-two change is a single relative signed source mark and its perpendicular reader, not a fresh four-history contraction. At the first-depth root the contrast is just \(\Delta s-y_1\Delta\tau\). An error in \(y_1\) cancels *exactly* in \(\det(\tau_2,E)\); an error \(\epsilon_R\) in the plug-in \(R_1\) translates the ratio difference by \(-\epsilon_R\). Hence a previously certified interval for \(R_1\) can be propagated independently of any conditioning of the parallel coefficient. This does not allow a gauge-coordinate derivative to replace fixed bare coupling.

For actual independent samples of the weighted undivided pair \((\tau_i,E_i)\), the linear-time distinct-history estimator is
\[
 [\det(\textstyle\sum_i\tau_i,\sum_i E_i)-\sum_i\det(\tau_i,E_i)]/[M(M-1)] .
\]
Its expectation is the required determinant under the original positive proposal with signed coefficients included; the same-history subtraction is necessary. The [paired variance formula](../ward_mass/WARD_SHARED_BATCH_PAIRED_VARIANCE.md) only uses one-history second moments of these joint marks. For the degenerate two-history component one can further bound its second moment by \(\operatorname{tr}(J^\top\Sigma_\tau J\Sigma_E)\) with \(J\) the determinant matrix, via the square of the symmetrized kernel bounded by the average of the squares. Fit any data-driven contrast on independent data or control its fitting uncertainty jointly. The required original denominator interval and contrast bound on the actual RG histories are still open.
