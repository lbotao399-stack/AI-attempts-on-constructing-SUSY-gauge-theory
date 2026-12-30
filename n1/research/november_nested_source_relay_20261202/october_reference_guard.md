# Centered October reference: sharper gap, adaptive transfer, and a genuine history obstruction

## 1. Same deterministic reference as PR #157

Use [the literal composed kernel at dcca26f](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcca26f87e9dd50114da3be53f0aa06591ec14cc/n1/research/cliff40_20261126/01/composed_kernel_and_gap.md), (2)–(7), (11), (15)–(25). Let \(b=3^j\) and use the actual centered \(Q=Q_j\cdots Q_1\) with each intermediate link evaluated by ordered bare fine-link products. Keep the full color contact \(c_r=I/3+Q_r c_{r-1}Q_r^T/3\), \(c_0=0\), and its determinant normalization. For \(j\ge1\), \(I/3\le c_j\le I/2\). This is neither the Stage30 corner coisometry and scalar \((1-b^{-1})/2\), nor an assertion about a history with stochastically independent intermediate links.

A single fine edge can occur repeatedly along a composed centered path; e.g. \(0\to3\to2\) traverses the edge between \(2\) and \(3\) twice. But count **total weighted incidence over all endpoint/path pairs** in the variance proof (15). At substep \(r\), \(1\le r\le j\), all paths for a fine endpoint stay in that endpoint's unique aligned scale-\(3^r\) cell at that substep. One fine edge is internal to at most one such cell. There are at most \(3^{4r}\) endpoints in that cell, the path weights over any one endpoint sum to one, and a substep's monotone path visits a given edge at most once. Thus total weighted incidence is at most \(\sum_{r=1}^j3^{4r}\le (81/80)b^4\). Across final cells there is no shared internal edge. Use the unchanged maximum length \(2(b-1)\) and the same variance/Cauchy–Schwarz argument to get
\[
 \|\psi\|^2-\|Q\psi\|^2\le
 \frac{81}{40}(b-1)b^4\sum_\mu\|(T_\mu-1)\psi\|^2.
\]
The actual reference pin is \(P=b^{-1}Q^Tc_j^{-1}Q\) and dominates \(2\|Q\psi\|^2/b\) in quadratic form. Therefore
\[
 \operatorname{Re}(D_W+P)\ge
 \left(m+\frac{20}{81(b-1)b^4}\right)I,\qquad
 \gamma_b=\frac{10}{81(b-1)b^4}
\]
is a gap when \(|m|\le\gamma_b\). Equations (19)–(24) of #157 still hold with this improved \(\gamma_b\), since their operator perturbation bound \(152\epsilon\) did not use the prior \(j\) in the gap estimate. The determinant of \(c_j\) cancels in a spin comparison at fixed fine links with seams on final cell faces, but must be kept when changing the gauge measure or the averaging map. This removes a logarithmic loss from the **reference**, not from the stochastic history.

## 2. Exact perturbative transfer to close matched histories

Compare real prescribed link arrays for the two stage averages \(Q_r,\widehat Q_r\) in common gauge and spin frames, with the same centered average and the same normalized ratio-three Gaussian at each step. Write \(\varepsilon_r=\|\widehat Q_r-Q_r\|\). Both are contractions; thus \(\|\widehat Q-Q\|\le\sum_r\varepsilon_r\) by telescoping. From the actual matrix contact recursion, \(\|c_r\|,\|\widehat c_r\|\le 1/2\) and
\[
 d_r:=\|\widehat c_r-c_r\|
 \le \tfrac13 d_{r-1}+\tfrac13\varepsilon_r,\qquad
 d_j\le\sum_{r=1}^j3^{-(j-r+1)}\varepsilon_r.
\]
Indeed the two cross terms in replacing \(Q_r\) and its transpose cost at most \(\varepsilon_r\|c_{r-1}\|\) each, and the remaining term costs at most \(d_{r-1}\). The inverse identity with both norms at most 3 gives \(\|\widehat c_j^{-1}-c_j^{-1}\|\le9d_j\). Hence
\[
 \|\widehat P-P\|
 \le \frac{1}{b}\left(6\sum_{r=1}^j\varepsilon_r+
                        9\sum_{r=1}^j3^{-(j-r+1)}\varepsilon_r\right).
\]
If the right side is at most \(\gamma_b/2\) and the microscopic Wilson matrix is unchanged, the matched history inherits a real gap \(\gamma_b/2\). A useful sufficient geometric condition is \(\varepsilon_r\le4\delta_r\), where all oriented input adjoint links of stage \(r\) differ by at most \(\delta_r\) in the common frame: the path has at most four such links, and telescoping contractions plus the disjoint cell row/column weights gives the bound. This demands weighted stage error \(O(b^{-4})\), not intrinsic curvature smallness on each level alone. Analytic source transport also needs a common complex chart with the perturbation paid there. No signed average or source normalization follows solely from the good histories.

The adaptive Gaussian *reference law* with a chosen nonzero starting covariance \(A_0=I/2\) is a different object: \(A_j=c_j+b^{-1}Q A_0 Q^T\), not \(c_j\). Conditional expectation transport in that reference can preserve a norm, but it does not replace the actual pinned contact, its scalar normalization, or the conditional history law.

## 3. Obstruction even when each gauge level is flat

In the actual two-step tagged October integration, allow independent compact intermediate links with their original positive-noise kernel; choose fixed terminal gauge links equal to the identity. On the bare fine field take identity links except \(U_0=i\sigma_3\) on a temporal seam placed at final cell faces. Bare plaquettes are identity. With the antiperiodic spin sign, seam adjoint/spin transport is \(\operatorname{diag}(1,1,-1)\), so every constant field in colors \(e_1,e_2\) is a zero mode of \(D_W(0)\). The first centered average \(Q_1\) is constant coisometry on these modes (no internal seam).

On each centered \(3^4\) cell at the intermediate level, take \(G_x=\exp(i\theta_x\sigma_3/2)\) with the 81 equally spaced phases \(\theta_x\), phase zero at the cell center. Set all intermediate links by \(U_{1;x,y}=G_xG_y^{-1}\) with this periodic site field, including intercell links. This level is pure gauge; all paths from the center to \(x\) transport by \({\rm Ad}(G_x^{-1})\), so each path average is identical to this matrix. The sum over \(x\) annihilates the constant transverse colors by the roots-of-unity identity. Consequently \(Q_2Q_1\psi=0\) on these bare zero modes. In the original joint quadratic form, take the intermediate Majorana variable equal to its prescribed stage-one mean of \(\psi\), and the terminal one zero. Both normalized pin residuals vanish, even if the literal W5 source convention uses unscaled stages. Thus the joint matrix has a kernel at \(m=0\) and its real quadratic form has a negative direction at \(m<0\). The bare variance argument cannot cover all actual histories, even if every separate gauge array has zero plaquette curvature.

The original October gauge kernels have Gaussian compact output noise with a prediction-independent normalizer; after site/bond tags are summed these gauge configurations are in compact history support, not a hard ordered-product constraint. This witness is pointwise; the zero locus need not have positive measure and no signed integrated failure follows. In the actual law one must keep all histories, using a good/bad relative expansion or another complete signed estimate. The existing signed-history fixed-\(k\) cluster result, and the separate spin-tail comparison built from it, do precisely that only at fixed admitted depth. None of the three arguments pool C17 suppliers or closes ultraviolet-to-terminal induction.

Exact comparison checks: run `node replay_october_reference_guard.js`. The artifacts preserve the two separate histories and make no score request.
