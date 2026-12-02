# Transport the signed mass jet without dividing at intermediate shells

Use the exact density transport of [the original Ward columns](../ward_mass/su2_signed_Ward_transport.md) before a terminal evaluation. Include all auxiliary gauges, gauge-tag and Grassmann contacts, and use transported marked coefficients in an enlarged module. Let \(T_j(m)\) denote the actual linear push on that module in a stipulated common coordinate convention, including any \(m\)-dependent field or source renormalization. \(T_j\) here is a map on signed coefficient densities, not the physical positive time transfer. Between two finite shell numbers, do not divide by the pointwise coefficient body of a generated shell.

Normalize the initial joint density by the common integrated signed AP \(Z(m)>0\) only once, with its full derivative in \(r'_0=(p'_0-(Z'/Z)p_0)/Z\). Each original normalized marked coefficient then obeys the algebraic recursion
\[
r_{j+1}=T_jr_j,\qquad r'_{j+1}=T_jr'_j+T'_jr_j.
\]
Actual kernel derivatives and explicit source coordinate derivatives are included; a later-shell local field derivative does not commute through a chart change without its own derivative terms. If a physical numerator uses independent histories, retain the tensor product of their propagated modules, so the Leibniz rule includes variation on both histories.

For specified positive coefficient weights \(w_j\), use weighted integrated coefficient norms. A kernel estimate \(\int w_{j+1}(y)\|T_j(y,z)\|\,dy\le\kappa_j w_j(z)\), and the analogous derivative bound \(\kappa'_j\), gives the exact unrolled estimate
\[
 \|r'_k\|_{w_k}\le
 \|r'_0\|_{w_0}\prod_{j<k}\kappa_j+
 \sum_{j<k}\|r_j\|_{w_j}\kappa'_j
             \prod_{j<s<k}\kappa_s .
\]
This doesn't require a positive or invertible conditional body at shell \(j\). It delineates the needed small derivative budgets in the actual generated source radii, rather than using repeated pointwise quotients or repeatedly paying a sign penalty.

A positive integrated \(Z\) cannot supply a pointwise normalized bound at a retained coordinate. For a real signed conditional row \(\mu_y\), its normalized testing norm is exactly \(\|\mu_y\|_{\rm TV}/|\mu_y(1)|\). For example, assigning two signed weights \(1,-1+\epsilon+m\) to \(y=0\) and weight \(1\) to \(y=1\) gives a global vacuum near one around \(m=0\), yet the local normalization at \(y=0\) has a zero at \(-\epsilon\) and a testing norm \((2-\epsilon)/\epsilon\) at zero. This is a structural fixture, not a Wilson counterexample. It shows why one-shell Cauchy control for a positive lifted body cannot automatically be bootstrapped to generated shells.

For commuting terminal source coordinates \(x,y\) and a nonzero terminal body \(b\), the mixed mass/Hessian readout \(F=-\log b\) satisfies
\[
b^3 F_{mxy}=-b^2 b_{mxy}
+b(b_m b_{xy}+b_x b_{my}+b_y b_{mx})-2b_m b_x b_y .
\]
One can propagate all polynomial jets first and divide only at the common terminal evaluation with its own margin. The actual \(\kappa_j,\kappa'_j\) and terminal determinant calibration on the tuned history remain to be proved. No signed trajectory closure is inferred.

## Use a coframe for the terminal relative residual

For consistently converted approximate rows at consecutive shells, use \(B_j=[c_j,u_j]\) and \(z_j=B_j^{-1}\tau_j=(P_j/W_j,\delta_j/W_j)^T\) where \(W_j=\det B_j\ne0\). With \(E_j=B_j^{-1}(B_{j+1}-B_j)\) and \(f_j=B_j^{-1}(\tau_{j+1}-\tau_j)\), the comparison and its mass jet are exactly
\[
 z_{j+1}=(I+E_j)^{-1}(z_j+f_j),\qquad
 z'_{j+1}=(I+E_j)^{-1}(z'_j+f'_j-E'_j z_{j+1}).
\]
In particular if \(\|E_j\|<1\), the actual drift is bounded by \(\|f_j-E_j z_j\|/(1-\|E_j\|)\), not by an absolute vacuum-scaled row error. Common positive rescalings of \(B_j,\tau_j\) have zero drift even when the scale varies with \(j\). Exact untruncated source transport with the same fine-unit physical evaluation has zero drift as well. The useful estimate must concern actual approximations or chart identifications at each shell, and may exploit cancellation in the residual. It must retain the true original \(\delta/W\) floor needed to convert to the physical Ward mass.
