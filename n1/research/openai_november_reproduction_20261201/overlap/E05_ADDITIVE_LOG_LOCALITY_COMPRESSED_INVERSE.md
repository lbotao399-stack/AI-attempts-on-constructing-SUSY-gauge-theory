# E05: additive-scale strict gauge locality by compressed inversion

This refines the existing first-physical-overlap-block high-current subtraction of E05, with unchanged score, exact AP source split and full retained coarse covariance. It introduces no new regulator or solved physical RG step.

Let \(L=D_m+Q^TQ\), \(G=L^{-1}\), and \(\operatorname{Re}L\ge c_* I\) on the actual admitted gauge field by C01. Center a site ball at \(x\), with projection \(P=P_R\), \(B=PLP|_{\operatorname{ran}P}\). Then
\[
B^{-1}-PGP=PG(1-P)LPB^{-1},\qquad \|B^{-1}\|\le c_*^{-1}.
\]
Indeed \(PGPLP=P-PG(1-P)LP\). Multiplying the identity on the left by the site row gives error at most \(C\exp(-sR)\) in row Hilbert norm, because C02 gives the weighted tail of the actual row of \(G\). Extending the compressed row by zero has the same order error. In particular artificial boundary conditions do not create or gap a mode of the physical operator; only the uniformly coercive true fluctuation precision is compressed.

Let \(L_K\) keep the exact finite-range average and truncate only the original gapped donor sign series at degree \(K\). Its uniform operator error is \(O(e^{-cK})\). Then \(PL_KP\) remains invertible for large \(K\), with inverse norm at most \(2/c_*\), and its central row differs from that of \(B^{-1}\) by \(O(e^{-cK})\) in Hilbert norm. Each entry of \(PL_KP\) depends only on the actual gauge links within \(O(K)\) of the original ball: the sign paths are formed on the original lattice first, then compressed. The \(\operatorname{Ad}\) action preserves the site projection, and all original AP signs are retained. Thus this is strictly gauge local with additive radius \(R+O(K)\), not product \(RK\).

Each of the finitely many E05 current-pair coefficient moments has fixed spatial degree. Inside the ball Cauchy–Schwarz costs only a polynomial in \(R\), and outside C02 bounds the exponentially summable tail after the fixed polynomial weight. Choose \(K,R\) sufficiently large constants times \(\log N\). Both errors are smaller than any prescribed inverse power and the original \(O(a^2\log N)\) normalized remainder is unchanged, while the actual strict physical dependence radius is \(O(a\log N)\). This approximates only the high subtraction coefficients. It neither replaces the exact global ordered-source identity nor requires a globally defined skew inverse. Dense local compression may cost more than the prior finite-path algorithm; no runtime claim is made.
