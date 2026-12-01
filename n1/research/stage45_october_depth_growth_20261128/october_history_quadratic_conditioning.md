# Uniform spectral conditioning for the exact linearized gauge history

Use the actual quadratic gauge forms at the flat identity terminal or about a linear terminal variation, as in [the distributed trial proof](october_history_nonlinear_distributed_lift.md). The original ratio-three October predictor derivative is written \(Q_j\) in this note. Coefficients \(c_j\) of its positive penalties have fixed upper and lower bounds. At each level \(j\) denote by \(E_j\) the complete real Lie-algebra edge space, with Euclidean norm, by \(d_j\) the discrete curl or the gradient as determined by its domain, and by \(R_j\) the restriction of site functions to the retained roots at level \(j+1\). The linear gauge covariance is
\[
              Q_j d_j\phi=d_{j+1}R_j\phi .
\]
The actual quadratic cost before elimination is
\[
 {\cal E}(a)=c_{\rm W}\|d_0a_0\|^2+
        \sum_{j<k}c_j\|a_{j+1}-Q_j a_j\|^2 .
                                                                  \tag{1}
\]
Coefficients incorporate the common quadratic normalization. Terminal \(a_k\) is fixed. The following real linear change of fluctuation variables preserves the complete number of degrees of freedom and makes the spectral interval uniform in depth. Its auxiliary projections are not spatially local.

## Separate the physical longitudinal mismatches

Split the Euclidean edge space as \(E_j=G_j\oplus E_j^\perp\), where \(G_j\) is the exact gradient subspace and \(E_j^\perp\) its orthogonal complement. This complement includes flat harmonic modes. Write \(a_j=a_j^\perp+d_j\theta_j\), with site functions taken modulo constants. Let \(\Pi_j^\perp,\Pi_j^\parallel\) be the projections and put
\[
 \bar Q_j=\Pi_{j+1}^\perp Q_j|_{E_j^\perp},\qquad
          y_j=\Pi_{j+1}^\parallel(a_{j+1}-Q_j a_j).
\]
The tuple \((a_j^\perp,y_j)_{j<k}\), together with the fixed terminal angle, is an exact linear coordinate system modulo the nested gauges. To check surjectivity, prescribe \(a_j^\perp\) and \(y_j=d_{j+1}\tau_{j+1}\). Write \(\Pi^\parallel_{j+1}Q_j a_j^\perp=d_{j+1}\eta_{j+1}\). Starting with the terminal \(\theta_k\), set the root values of \(\theta_j\) by
\[
 R_j\theta_j=\theta_{j+1}-\tau_{j+1}-\eta_{j+1}
\]
modulo constants, and extend arbitrarily to all other sites on that level. This realizes the mismatches. Two realizations differ by gradients whose site functions satisfy the nested root restrictions and are zero at the terminal modulo constants. They are precisely the allowed gauges. The centered nested forests choose a linear representative of this same quotient.

Orthogonality at each level gives the exact energy
\[
       {\cal E}=c_{\rm W}\|d_0a_0^\perp\|^2+
           \sum_{j<k}c_j\bigl(
             \|a_{j+1}^\perp-\bar Q_j a_j^\perp\|^2+\|y_j\|^2\bigr).
                                                                  \tag{2}
\]
In particular the longitudinal mismatches are kept as independent Gaussian modes rather than dropped by passage to a gauge quotient at each level.

## Uniform one-level precisions

Let \(H_j\) be the minimized transverse quadratic energy through level \(j\) with \(a_j^\perp\) retained, so \(H_0=c_{\rm W}d_0^\dagger d_0\) on \(E_0^\perp\). Minimization over all earlier \(y_l\) sets them to zero and introduction of their Gaussian integrals would give only explicit scalar factors in the quadratic model. The matching upper and lower classical comparison of [the distributed trial proof](october_history_nonlinear_distributed_lift.md), applied through this truncated history with arbitrary terminal fluctuation, gives
\[
 c\|d_j a\|^2\le\langle a,H_j a\rangle\le C\|d_j a\|^2
         \quad (a\in E_j^\perp)
\]
with depth-independent \(c,C\). This estimate includes \(j=0\).

The one-level forest coercivity also gives the gauge-quotient Poincaré bound
\[
   \|a\|^2\le C'\bigl(\|d_j a\|^2+\|\bar Q_j a\|^2\bigr)
                  \qquad(a\in E_j^\perp).                       \tag{3}
\]
Indeed pick a coarse gradient to remove the longitudinal component of \(Q_j a\), extend its site function to the fine retained roots, and apply this fine gauge change. Its predictor is now the transverse \(\bar Q_j a\) by covariance. Next put the fine intra-cell forest to zero with a root-fixed change, which preserves this predictor and the fine curl. At terminal zero the original one-level identity coercivity for the *raw* nonforest links bounds its fine-link norm by \(C(\|d_j a\|+\|\bar Q_j a\|)\). The horizontal norm \(\|a\|\) is the minimum over these gauge representatives, so (3) follows. Here only the actual one-step predictor and its original intrinsic forest comparison are used.

Put \(L_j=H_j+c_j\bar Q_j^\dagger\bar Q_j\) on \(E_j^\perp\). Equation (3) gives its positive lower spectrum uniformly in \(j\). Its upper spectrum is uniform because the curl has bounded incidence, \(H_j\) has the comparison above, and \(\bar Q_j\) contracts by \(1/3\) in the quotient. Each \(L_j\) is therefore invertible and shares a fixed spectral interval.

## Exact Schur coordinates and the remaining locality problem

Define \(S_j=L_j^{-1}c_j\bar Q_j^\dagger\) and \(z_j=a_j^\perp-S_j a_{j+1}^\perp\). Completing the square exactly at level \(j\) gives its \(z_j^\dagger L_j z_j\) term and the next transverse quadratic
\(H_{j+1}=c_j I-c_j^2\bar Q_j L_j^{-1}\bar Q_j^\dagger\).
Successive shifts are triangular, with determinant one in independent horizontal and longitudinal coordinates. Thus
\[
 {\cal E}(a)=\langle a_k^\perp,H_k a_k^\perp\rangle
       +\sum_{j<k}\bigl(\langle z_j,L_j z_j\rangle
                           +c_j\|y_j\|^2\bigr).
\]
This proves uniform spectral intervals for all quadratic fluctuation variables of the exact linearized compact history, even though raw staircase or scalar-weight mismatch coordinates fail. All independent modes are represented; the argument changes the auxiliary *quadratic* coordinates and does not replace any nonlinear kernel.

The Hodge projections and the quotient Schur operators are not shown to have the finite-range or uniform exponentially weighted row estimates needed for the complete one-copy proof. An actual nonlinear counterpart also requires a covariant coordinate transform through compact rough histories, exact Haar and action compensators, and a uniform relative lower energy controlling the bad collars. Controlling these spatial and nonlinear issues, and the independent Majorana mass and physical source norms, remains necessary for a depth-uniform output-to-input result.
