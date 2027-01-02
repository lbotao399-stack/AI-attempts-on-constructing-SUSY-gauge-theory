# Joint ratio/tail microscopic price without a square-root loss

Issue 305, adjoint-overlap U04/U08 regular/forced source estimates. Input `45ce40323324dbb3897467e97e394b13cbe824d3`, identical local source blobs on `efa38049a1b4191cabece8660b2b4a24063448e4`. Li Botao, operator; OpenAI Dot, 2 January 2027.

**Bounded result.** On an admitted selected physical common chart, replace the square-root activity price in November (10.27) followed by the fourth-root tail loss in (12.5) with an arbitrarily near-linear price for the exact Gaussian ratio factors, while retaining all distinct companion representatives and fixed-order derivatives. The common chart covariance and actual ratio-coefficient producers remain inputs; the result is not an all-history reconstruction or U04/U08 grade claim.

## Original sources and law

In the pinned [November manuscript, pp. 124–129, 152–155](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02), (10.19) uses the symmetrized window covariance and (10.20) supplies its uniform positive operator bounds. Proposition 10.7 writes the exact linear and quadratic density-ratio coefficients as ordered index products; (10.26) and the linear residual bound give an envelope \(b_\gamma P_\gamma(Z)\), with \(P_\gamma=1+|Z_i|^2+|Z_j|^2\) (omit an unused endpoint). The original (10.25) proof sums square roots before taking the coupling small. Formula (12.4) tests one event per *distinct physical index*, with all factors attached to that same representative; (12.5) then uses one conditional Gaussian law. The active repository uses this exact scheme in [Components §§2–4](overlap_occupied_components_dec24.md), including the complex marginal prefactor. Keep the [31 December common-frame erratum](overlap_occupied_integrand_dec24.md) in force: the raw field and its root-aligned auxiliary compatible comparison must already be on the same physical chart. No separate frame completion is allowed by the following estimate.

## Positive envelope on the stated physical marginal

Fix all actual tags, selected windows, frozen values and output links, as in (12.5). Let \(Z\) have the **centered** real Gaussian marginal of that selection, with covariance \(C\le K I\). This is the literal variable of November (10.27), which explicitly takes \(Z\sim N(0,C_I)\) conditional on fixed selection, shared samples, trees and frozen values, not the affine physical coordinate \(a\). Components §2 sets \(a=\bar a+gZ\), places the residual linear term in the ratio exponent, and identifies the absolute complex marginal as a constant times \(N(0,yC_I/\operatorname{Re}\beta)\). Components §4 tests \(|Z_i|\ge c_LS_y\) directly. Thus no uncharged deterministic mean enters the tail or determinant below; a tail in the noncentered affine variable would require a separate threshold reduction. The real blocks have three colour coordinates. Let \(Y\) be any set of distinct selected original ratio terms, and let \(T\) be the set of distinct original companion representatives. Retain the full list of endpoints, including coincident endpoints. Put \(0<b_\gamma\le1\), \(u_\gamma=b_\gamma^\theta\) for a fixed \(0<\theta<1\). Define the actual exponential budget

\[
 M=\sum_{\gamma\in Y} u_\gamma\big(\Pi_{i(\gamma)}+\Pi_{j(\gamma)}\big),\qquad R=\sum_{\gamma\in Y}u_\gamma.
\]

Here \(\Pi_i\) projects onto the real coordinate block at the original physical index. This counts twice when two endpoints coincide. For a fixed order \(k\) of derivatives through the held-chart rules, let \(c_k\ge2\) be a fixed constant made explicit below. Require \(\|M\|\le 1/(32Kc_k)\). By (10.26), the ordered products with \(n\ge1\) carry \(e^{-c_Lrn}\), with positive jump decay and at most polynomial support count after the endpoints are fixed. Replacing their entire coefficient bound by its \(\theta\)-power leaves \(e^{-\theta c_Lrn}\) and positive jump decay. For clarity, reserve one half of the remaining jump rate to pay the root/displacement count. Summing the other half of the jump rate over each intermediate physical lattice index costs at most a fixed \(C_{L,\theta}\), uniformly in the period (the periodic exponential sum is bounded by the lifted infinite-lattice sum). The resulting terms with chain order \(n\ge1\) are bounded by \(C_{L,\theta}^{n+1}(1+n)^{C_{k,\theta}}(1+(1+n)r)^{C_{k,\theta}}e^{-\theta c_Lrn}\), including the fixed support and starting-block count of (10.26). The polynomial in \(n\) is bounded by a fixed exponential factor in \(n\); thus summing the orders is controlled by a geometric series with ratio at most \(C_{L,k,\theta}(1+r+\$)^C e^{-\theta c_Lr}\). This tends to zero for fixed \(\theta\) and fixed order after delay, exactly as the square-root argument of (10.25). The linear part has the \(te^{-c_Lr}\) residual with \(g^{-1}t=\$\); its \(\theta\)-power is likewise summable in the same fixed-rate decay. Thus the budget holds on the actual reference marginal where (10.20) and the ordered estimates already hold, without a rank or volume restriction. It does not follow merely by taking a \(\theta\)-power of a summed square-root norm; the termwise path decay is needed.

Let derivatives be allocated to the selected ratio factors (not the hard tests) with total order at most \(k\). With the actual normalized derivatives and held-coordinate velocities, factor out the support polynomial \(A_k\) for the struck entries using (12.7) and Proposition 10.7 as in (12.8); it costs only a fixed polynomial in the actual total read support and schedule constants. In the normalized derivatives of a component, only the at most \(k\) struck factors receive these costs. In a cover of size \(n\), the relevant regular/frozen coordinates and derivative locations are bounded by \(C_L(1+b)^4 n\); even unrestricted choices of up to \(k\) such locations cost at most its \(k\)-th power. The direction-transfer distances are bounded by the component diameter (including its recorded paths), not a whole-period diameter. The spare cover/state path rate absorbs the resulting fixed polynomial; no count of all lattice locations is needed. This uses the full protected component read rule of (12.6)–(12.8). For each struck entry, the chain rule expresses its derivative as \(e^{\phi_\gamma}\) times a sum of products of at most \(k\) derivatives of \(\phi_\gamma\). Each such derivative is bounded by \(b_\gamma P_\gamma\) times its actual support polynomial. Hence, for \(1\le l\le k\),

\[
 (b_\gamma P_\gamma)^l e^{b_\gamma P_\gamma}
 \le b_\gamma^{1-\theta}(u_\gamma P_\gamma)^l e^{u_\gamma P_\gamma}
 \le C_k b_\gamma^{1-\theta}e^{2u_\gamma P_\gamma}.
\]

Here \(b_\gamma^l/u_\gamma^l=b_\gamma^{l(1-\theta)}\le b_\gamma^{1-\theta}\), and \(x^l e^{-x}\le l^l\) for \(x\ge0\). An unstruck entry obeys the same bound with \(l=1\) by \(|e^z-1|\le|z|e^{|z|}\). The coefficient constants and order allocation can be pulled into \(A_k C_k^{|Y|}\); choose \(c_k=2\) here (or enlarge it for a finite list of initial envelopes). In particular the product of differentiated and undifferentiated ratio factors is bounded by

\[
 A_k C_k^{|Y|}\prod_{\gamma\in Y}b_\gamma^{1-\theta}
 \exp(c_k R+c_k Z^t M Z).
\tag{1}
\]

This bound keeps every original mixed factor. It does not create new independent terms for repeated endpoint events.

## One determinant estimate, including the companion events

Let \(E_T=\{|Z_i|\ge h_i\;\forall i\in T\}\) with actual thresholds \(h_i\ge c_L S_y\) from Components §4. Let \(P_T=\sum_{i\in T}\Pi_i\), \(\lambda=1/(32K)\), \(D=c_k M+\lambda P_T\). Then \(\|D\|\le1/(16K)\). By exponential Markov directly in the product,

\[
 \begin{aligned}
 \mathbb E[e^{c_k Z^t MZ}1_{E_T}] &\le e^{-\lambda\sum_{i\in T}h_i^2}\mathbb E[e^{Z^t D Z}]\\
 &=e^{-\lambda\sum h_i^2}\det(I-2 C^{1/2}DC^{1/2})^{-1/2}\\
 &\le\exp(-\lambda\sum h_i^2+2K\operatorname{tr}D)\\
 &\le\exp(-\lambda\sum h_i^2+12K c_k R+6K\lambda |T|).
 \end{aligned}
\tag{2}
\]

Indeed every eigenvalue of \(2 C^{1/2}DC^{1/2}\) lies in \([0,1/8]\), and \(-\log(1-x)\le 2x\) there. Also \(\operatorname{tr}M\le6R\) and \(\operatorname{tr}P_T=3|T|\). No independence is used. In case of a degenerate ambient coordinate completion the determinant formula holds after changing to standard normals and using the positive semidefinite square root; the actual marginal itself is positive by (10.20).

A fixed-order density score or remaining derivative polynomial in \(\|Z\|\), on the union of all coordinates read by the same record, costs a support polynomial. It may be included by exponential tilting: for normalized Gaussian under the positive tilted density its covariance is \(C^{1/2}(I-2C^{1/2}DC^{1/2})^{-1}C^{1/2}\le(8/7)K I\). For integer \(m\ge0\), \(\mathbb E\|Z\|^{2m}\le((8/7)K)^m N(N+2)\cdots(N+2m-2)\), where \(N\) is the dimension of this *actual marginal*. This follows by the norm bound after writing the Gaussian as a linear image of independent standard normals. Thus polynomial moments at fixed \(m\) do not consume a tail factor. The dimension is bounded by the number of protected coordinates of the component, as in the original support price. The pointwise compulsory seed product can be multiplied once using (11.5), with the hard arguments fixed. All Borel hard tests remain unchanged and no derivative is passed through an indicator.

Combining (1) and (2), \(R\le |Y|\) and fixed colour multiplicity yields a near-linear ratio activity price \(\prod b_\gamma^{1-\theta}\) with a single additional fixed constant per ratio label, plus one exponential factor per distinct physical tail representative. In the fixed-order source hit sum the path count can use any fixed portion of the residual connected decay. Complex coupling absolute values have the already extracted determinant prefactor of Components §2; it is a cover cost \(e^{\epsilon_L(y)n}\), not a second Gaussian law. This gives a direct same-law bound for the mixed changed-source receiver's ratio/tail subset. It does not provide the missing canonical actual stationary chart/row coverage, the full Pfaffian owner roster, or proof that all source classes satisfy the common generated-step bounds. In particular there is no grade transition.

Finite replay command: `python3 -I -B check_mixed_ratio_tail_tilt_jan02.py`. Output: `PASS: 48 correlated Gaussian tilt cases including coincident endpoints; fixed-order pointwise envelopes.` This floating-point diagnostic supplements the analytic inequalities and does not test generation of the physical chart.
