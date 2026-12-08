# B02: four-soft swap and conditional row intersections

Use the genuine exterior \(Z\) and positive mass \(m=c_0/N\) of the hard-corner bound. Let \(\mu(da,db)\) be the true conditional law and \(\nu_A,\nu_B\) its two marginals. Let \(S(a,b)\) denote the actual full-matrix soft event. Under two original conditional replicas set
\[
 C=S(a,b)\cap S(a',b')\cap S(a,b')\cap S(a',b).
\]
This event is invariant when the \(b\) coordinates are exchanged. It is important not to replace it by softness of the original pair alone.

Write \(U\) for the product density before the exchange and \(V\) for the exchanged product density. The signed contribution on \(C\) is
\[
 T_C=\tfrac14\int 1_C\,\Delta F\,\Delta G\,(U-V)
     =\tfrac12 E_{\mu^{\otimes2}}\big[1_C\,\Delta F\,\Delta G\big].
\]
The second equality follows by exchanging the \(b\) coordinates in the \(V\) integral; the product of differences changes sign while \(C\) stays fixed. The remaining hard term has absolute value at most \(C_JN^{-J}\sqrt{V_\mu(F)V_\mu(G)}\) by the true four-corner bound. Thus there is no ratio of Pfaffians in the remaining signed integral, but its sign and size remain unknown.

Set \(D_F=\tfrac12 E_{\mu^{\otimes2}}[1_C(\Delta F)^2]\). Conditional independence of \(b,b'\) given \(a,a'\) gives
\[
 D_F=\tfrac12\int(\Delta F)^2 q_A(a,a')q_A(a',a)\,\nu_A(da)\nu_A(da'),
 \qquad
 q_A(a,a')=\Pr_{b\mid a}\{S(a,b),S(a',b)\},
\]
and analogously \(D_G\) with the two roles swapped. Hence \(|T_C|\le\sqrt{D_FD_G}\). This refines the soft-variance estimate: omitting the crossed tests replaces the product \(q_A(a,a')q_A(a',a)\) by \(\Pr(S\mid a)\Pr(S\mid a')\) and gives \(D_F\le p_Z^2 V_{\mu\mid S}(F)\). The exact extra gain is determined by intersections of soft rows on the original positive Pfaffian conditional law. Neither single-history low-mode counts nor bounded swap odds in the hard sector supply those intersections. When \(C\) holds almost surely the signed expression can still have either sign, as ordinary conditional covariance can.

As a finite algebra check (not a gauge fixture), take positive integer weights \((2,3,5),(7,11,13),(17,19,23)\), soft rows \((1,1,0),(1,1,1),(0,1,1)\), and probes \(F=(1,4,-2)\), \(G=(3,-1,5)\). With common denominator \(2\cdot100^2\), the signed numerator is \(-456\) with or without the saturated swap score on \(C\), and the row-intersection form gives \(75222\) for \(D_F\), equal to direct summation. This check does not use the spectral assumptions.

The covariance of conditional means, the actual row-intersection estimate with the original marks, and the full B02 gate remain open.
