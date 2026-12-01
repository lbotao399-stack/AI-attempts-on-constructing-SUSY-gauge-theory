# Global compact gauge-only body bounds for the reference family

Use the positive compact reference \({\cal R}_j\) of [the curvature reference note](october_history_positive_curvature_reference.md) and the exact original tagged October kernel in one step. The microscopic gauge density here is \(\exp[-{\cal R}_j(U)/g^2]\), with no fermion factor. Let \(Z_j^{\rm g}(V)\) be its actual terminal body, with all original gauge kernel normalizers. For every real compact terminal link field \(V\), including rough fields, all \(0<g\le g_0\), and all reference indices \(j\), there are fixed \(c,C>0\) such that
\[
 N_K(g)\,g^{dV_c}\,e^{-CV_c-C\,S_W(V)/g^2}
 \ \le Z_j^{\rm g}(V) \le\
 N_K(g)\,g^{dV_c}\,e^{CV_c-c\,S_W(V)/g^2}.                 \tag{1}
\]
Here \(V_c\) is the number of retained cells, \(d=732\) is the real nonforest dimension per ratio-three cell, \(S_W(V)=\sum_p\operatorname{price}(V_p)\), and \(N_K(g)\) is the exact product of original prediction-independent gauge penalty normalizers at that step. Constants are independent of volume and holonomy. This bound concerns the actual global scalar output for the prescribed gauge-only input. It does not supply a small opposite reference compensation on the whole field space.

In the nested rooted frame and one-step principal coordinates \(U=E(V)\exp(iu\cdot\sigma/2)\), put \(s=\|(U_p-I)_p\|_2\) and \(x=\|(V_e-Q_e^{\rm g}(U;t))_e\|_2\) for any complete fixed tag assignment. The original compact absolute one-step comparison gives
\[
 \|u\|_2+\|(V_p-I)_p\|_2\le C(s+x).
\]
For the relative fine links, compare every internal nonforest link to its root–link cycle, and every crossing to the thin path between its two roots. The transport loop is filled in their bounded patch. Then compare the thin transporter to the true prediction by the original tagwise predictor-versus-thin bound, and compare that prediction to the actual \(V_e\) by its own defect. This proves the first term because \(E(V)\) copies precisely that coarse edge on each crossing, and principal angle norm is comparable to the corresponding fundamental chord. For the terminal faces compare them to thin faces by telescoping four link differences, and fill the thin \(3\)-by-\(3\) rectangle by fine plaquettes. All sums use uniform cover incidences; no small terminal curvature is required.

By the positive reference comparison, the full original exponent before dividing by \(g^2\) is bounded below by \(c(s^2+x^2)\). The last inequality thus pays both \(c\|u\|_2^2\) and \(cS_W(V)\). Average over the original tags, whose full site and bond distribution has mass one at each fine \(U\). Haar in each independent principal coordinate has bounded density on its compact ball; the Gaussian upper integral is at most \(C g^3\) per link. This proves the upper bound.

For the lower bound take \(|u_e|\le g\) for every independent fine link. At the staircase all fine faces are identity or one terminal face, in the one-step geometry. A bounded local word difference and the fixed incidence then give \(s^2\le C(S_W(V)+g^2V_c)\) throughout this set. The same bound holds for \(x^2\) for every tag: the true prediction differs from thin by at most \(C s\) in summed norm, and the thin path differs from its staircase value \(V\) by \(O(g\sqrt{V_c})\). The compact upper comparison \({\cal R}_j(U)\le C s^2\) now gives \(G_{\rm tag}\le C S_W(V)+C g^2 V_c\) uniformly. Each fine relative Haar ball has mass at least \(c g^3\) for small fixed \(g_0\), by the principal-density lower bound near zero. Sum original site and bond tags, using total mass one without dividing by any potentially zero weight. Multiply by the exact normalizer \(N_K(g)\) to conclude (1).
