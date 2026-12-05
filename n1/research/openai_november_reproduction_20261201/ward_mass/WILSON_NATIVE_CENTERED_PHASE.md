# Native Wilson first centered phase response is nonzero on a genuine A-heatbath leaf

Scope: literal heavy \(N=36,m=-1/2,\beta=4\log36\) AP Ward source fixture of PR #268. This is a conditional counterexample to universal angular-drift cancellation, not the unrestricted Ward sign, not an asymptotic assertion at general \(N\), and not the physically separate near-pole mass route.

## Exact conditional star and two normalizations

Use the actual clock-\(4\) Wilson leaf of the previously verified native \(4\!-\!5\!-\!6\) spectator chain (proof and native AP cross replay pinned at 6f21d72e94258e400f5e79a09cbdf0ea923958d7, WARD_NATIVE_THREE_LINK_PATH_LEAF_ELIMINATION.md and companion cross runner). Fix clocks \(5,6\) to specified off-axis values and retain both original source marks at clocks \(0,11\); all other fine links remain as in that physical fixture. The free clock-\(4\) spatial link is private to the actual ordered-product coarse fiber: clock \(4\) is not a temporal root multiple of three, so no retained ordered spatial path contains this fine link. No other free or solved link changes, while every tested propagator/sea row still uses the actual released link. With actual neighboring center link \(y\), its conditional Wilson factor is exactly \(e^{h\cdot q}\), \(h=\beta(5e_0+y)\), with positive normalization; no model Wilson marginal substitutes for it.

Let \(F_j(q)\), \(j=0,\ldots,5\), be the original undivided native signed rows in the runner's fixed order, and let \(F_v(q)\) be its separate vacuum row (readout index 6). Every output is in the original normalized-free-Pfaffian units of that fixture, one common positive factor that cancels in all quotients below. Let \(A=\sum_j\lambda_j|F_j|\) using exactly the declared positive absolute weights, including \(F_v\) if prescribed; write \(a=\int A\,dW\), \(\nu=A\,dW/a\), \(R_j=F_j/A\) with zero-value convention on its null set. All signed integrals are computed directly, not \(|F_j|\) and not quenched \(F_j/F_v\). The optional separate \(R_v\) ratio is integrable against \(\nu\) whether or not the vacuum row is in \(A\), since \(\int |F_v|dW<\infty\); pointwise \(A=0\) contributes nothing to the formulas whenever the vacuum row is included. If it is not included and \(A=0\) on a positive Haar subset, keep the formulas as signed-quotient identities instead. In these analytic polynomial fibers at least one included nonzero row is not identically zero; a real-analytic nonzero polynomial restricted to connected \(S^3\) has zero set of Haar measure zero, so the same original \(\nu\) identities hold in the two checked fibers.

For direction \(i=1,2,3\) define
\[
 L_i(q)=\frac{(h\cdot q)(h_0q_i-h_iq_0)}{|h|^2}.
\]
Here \(e_i\) is a frozen tangent-direction label in the same covariant exterior frame as the actual native links and source axes, not a new scalar gauge-invariance claim for an absolute coordinate. The two linear factors correspond to orthogonal vectors \(h\) and \(h_0 e_i-h_i e_0\); hence \(|L_i|\le1/2\), \(L_i(-q)=L_i(q)\), and \(E_WL_i=0\) exactly by angular reflection around the true staple axis. This pure Wilson cancellation does **not** imply a cancellation with the complete source polynomial. In particular the full center-evenness \(F(-q)=F(q)\) is different from the single transverse reflection.

Put \(I_j=E_WF_j\), \(B_j=E_W[L_i F_j]\) and \(Q_j=(B_j I_v-B_v I_j)/I_v^2\) when \(I_v\ne0\). This quotient is the exact derivative at zero of \(\int e^{tL_i}F_jdW/\int e^{tL_i}F_vdW\), with the original signed physical vacuum in the denominator. It is not a logarithmic derivative taken at a pointwise Pfaffian zero. More directly, the old physical Ward mark compared against its measured conditional vacuum ratio \(S_j=R_j-(I_j/I_v)R_v\) has \(\mathbb E_\nu S_j=0\). Therefore
\[
 \operatorname{Cov}_{\nu}(L_i,S_j)=\frac{I_v}{a} Q_j .
\]
The possibly unknown true \(\mathbb E_\nu L_i\) cancels exactly; the full \(A\) normalization is untouched. Under one exact conditional heatbath, the predictable drift of this contrast from the current link \(q\) is \(-S_j(q)\); its first centered phase component is the negative of the displayed covariance. Stationarity still gives zero average *unweighted* drift. Thus the counterexample concerns the first angular phase component of the actual centered drift, not a contradiction to stationary Gibbs sampling.

## Finite physical stiffness and full degree-six check

In both original fixed-center cases the unmodified signed rows are exactly the 24+6 AP Schur/cofactor rows of the prior native cross runner. The 6-dimensional *leaf* averaging path still uses all 361 possible paired minor terms and takes no pointwise leaf Pfaffian inverse. After multiplying by the physical quadratic \(L_i\), use normalized tilted \(S^3\) monomial moments through degree six from the full labeled-pair derivative formula for \(Z(|h|^2)\). This computes the exact signed \(B\) vector, including all contacts. The conditional Wilson leaf factor is normalized once in both calculations.

The independent route uses the same full 24+6 AP blocks but evaluates each raw source and vacuum at actual leaf quaternions, multiplying the actual \(L_i\) afterwards. Rotate by the unit quaternion \(h/|h|\) to put the tilted field along the scalar axis. The product polynomial is even under the antipode and of leaf degree at most six. On \(S^2\) in the transverse directions use the positive 26-node rule consisting of 6 axes (weight \(1/21\) each), 12 edge diagonals with two coordinates \(\pm1/\sqrt2\) (weight \(4/105\) each), and 8 cube diagonals \((\pm1,\pm1,\pm1)/\sqrt3\) (weight \(9/280\) each). Exact sphere moments through degree seven follow by sign symmetry and the double-factorial formula for even exponents. Angular averaging leaves a polynomial of degree at most three in the squared scalar coordinate; use the earlier certified positive two-node Gaussian rule for the exact \(\mathrm{Beta}(1/2,3/2)\) scalar square tilted by \(\cosh(|h|\sqrt t)\). Thus the resulting 52-node angular/radial rule is exact for the \(L_i\)-marked integrand, not a sampled variance estimate.

All 56 directed raw intervals from the unmarked and three marked routes across the two physical cases overlap their independently recomputed intervals. Every tested \(Q_j\) (2 cases × 3 tangent directions × 6 original source rows) separates from zero. Two illustrative bins:
\[
\begin{array}{c|r|c}
\text{case}&\text{tangent axis}&Q_0\text{ (original first electric row)}\\\hline
0 &3& (2910,2911)\cdot10^{-22}\\
1 &1& (-2739,-2738)\cdot10^{-22}.
\end{array}
\]
These signs use the same clock-\(4\) leaf, true staples, fixed source and sea, actual \(\beta=4\log36\), and heavy mass; no comparison to a beta-infinity saddle is needed. Raw directed interval data: WILSON_NATIVE_CENTERED_PHASE_DATA.json. Replay: replay_WILSON_NATIVE_CENTERED_PHASE.mjs (derived from the existing physical native cross runner, extending its degree and adding independent higher angular precision). Neither the small magnitude nor the two opposite signs supports averaging it out over genuine unrestricted exteriors; this computation proves only that conditional private-axis cancellation is not a valid universal identity. A physical unrestricted sign still needs actual exterior weighting, signed normalization, and the correct independent-history determinant.

## Quantitative true-\(A\) denominator control for the counterexample

For each unmarked row the original private spectator degree is at most four and it is center even. The even \(S^3\) spherical harmonic space through order four has degrees \(0,2,4\) and dimension \(1+9+25=35\). Its reproducer diagonal is the constant 35 (equivalently its zonal kernel is \(3-48t^2+80t^4\)), so \(\|F_j\|_\infty\le\sqrt{35}\,\|F_j\|_{L^2(d\sigma)}\). The antipodal quotient of the 600-cell has 60 equally weighted sites and integrates this \(F_j^2\) exactly, independently of the Wilson tilt, since \(F_j^2\) is an even polynomial through degree eight. The companion exact structural check verifies 495 monomial moments for the 600-cell and 120 for the degree-seven angular rule. An interval evaluation of the full actual AP rows at all 60 uniform nodes bounds every signed row supremum by six times its largest directed sample modulus. For case 0 the result in the runner's raw units is
\[
 \sup|F_j|<10^{-13}\quad(j=0,\ldots,5),\qquad
 \sup|F_v|<6,\qquad I_v>0.97 .
\]
The denominator \(a\) in the actual \(A\)-tilted conditional is therefore at most \(U=10^{-13}\sum_{j=0}^5\lambda_j+6\lambda_v\), where \(\lambda_v=0\) if the vacuum is not included in the absolute reference. With the actual fixed positive source weights this gives the explicit oriented lower bound
\[
 \operatorname{Cov}_{\nu}(L_3,S_0)>2.8\cdot10^{-19}/U .
\]
No \(\lambda\) is redefined or absorbed into the comparison. The resulting predictable angular heatbath drift has the opposite sign. The signed physical quotient derivative \(Q_0\) is already independent of the arbitrary common raw units, as is the full true-\(A\) covariance with its normalization. The optional supremum data are in WILSON_NATIVE_CENTERED_PHASE_SUP_DATA.json. The structural checker check_WILSON_NATIVE_CENTERED_PHASE_CUBATURE.mjs also checks all 36 recorded directed nonzero quotients when the two JSON paths are provided.

## Nonzero first phase derivative of the original nonlinear Ward ratio

The obstruction also holds for the native ratio itself, not only a selected linear source contrast. Define \(I_j(t)=E_W[e^{t L_i}F_j]\), \(I_j'(0)=B_j\). In existing native row order form
\[
 P(I)=2(I_1I_2-I_0I_3),\qquad
 \widehat\delta(I)=-2(I_4I_1+I_5I_0).
\]
These are products of independently integrated raw histories, not the mean of a same-history quadratic. At the two fixed exteriors the baseline determinant is nonzero by directed interval. Thus
\[
 \left(\frac{P}{\widehat\delta}\right)'(0)
 =\frac{P'(0)\widehat\delta(0)-P(0)\widehat\delta'(0)}
        {\widehat\delta(0)^2}
\]
is determined by the same exact interval products. Both quadratics are homogeneous of degree two, so this derivative is the same if one centers the phase by the **actual** \(A\)-law mean and uses normalized signed rows in that true law, or uses the physical signed vacuum normalization. A common scalar tilt factor cancels. No conditional \(F_j/F_v\) or single-history product is introduced. Directed first phase slopes separate from zero for all six feature/case pairs: case 0 axis 3 lies in \((6.734,6.735)\cdot10^{-6}\), and case 1 axis 1 lies in \((-2.905,-2.904)\cdot10^{-3}\). The full sign differs across these achieved exteriors; universal centered phase cancellation is false on the original ratio itself at the actual finite \(\beta=4\log36\). Replay check_WILSON_NATIVE_CENTERED_PHASE_RATIO.mjs takes the raw JSON and reconstructs all six exact nonzero interval slopes; the corresponding output is WILSON_NATIVE_CENTERED_PHASE_RATIO_DATA.json.

## Exact estimator control that preserves the Ward mean (not a physical symmetry)

For both actual conditioned exteriors one can remove this first phase layer **from the estimator**, while keeping the physical mean intact. Set \(\bar L_i=B_{v,i}/I_v\), \(T_i=(L_i-\bar L_i)F_v\), \(C_{ik}=E_W[(L_i-\bar L_i)(L_k-\bar L_k)F_v]\). Construct
\[
 F_j^\perp=F_j-\sum_i b_{ji}T_i,\qquad
 C b_j = \big(B_{j,i}-I_j\bar L_i\big)_{i=1}^3 .
\]
All \(E_WT_i=0\) by their signed-vacuum definition. Thus \(E_WF_j^\perp=I_j\) and the original native independent-history \(P,\widehat\delta\) means are unchanged, but \(E_W[L_i F_j^\perp]=I_j\bar L_i\) and the exact centered phase covariance of the modified vacuum-normalized contrast is zero. This does **not** mean that the original physical row has zero phase drift. If the physical calculation evaluates a tilt derivative or new sources, the removed term must be explicitly restored, not treated as a symmetry. Conditioning-dependent zero means can be integrated by Fubini only when the control is evaluated on that actual exterior.

The degree-eight tilted minor calculation gives outward \(C\succ0.0105\,{\bf1}\) by the strictly positive Gershgorin row margins in both checked cases, and all \(|b_{ji}|<4\cdot10^{-17}\) in the fixed raw units. This provides a well-conditioned actual signed-vacuum phase-control solve, not an assumed global positivity of \(F_v\). If \(\lambda_v>0\) in the genuine reference, the normalized correction is bounded by \(\sum_i|b_{ji}|(\tfrac12+|\bar L_i|)/\lambda_v\) since \(|F_v|/A\le1/\lambda_v\), avoiding a newly singular control at pointwise zeros. The degree-eight direct tilted computation and its interval coefficients are in replay_WILSON_NATIVE_CENTERED_PHASE_CONTROL.mjs / WILSON_NATIVE_CENTERED_PHASE_CONTROL_DATA.json. Unlike the degree-six counterexample, this extra control calculation uses the direct moment route only. No total variance reduction, unrestricted exterior phase cancellation, or score increase is inferred.
