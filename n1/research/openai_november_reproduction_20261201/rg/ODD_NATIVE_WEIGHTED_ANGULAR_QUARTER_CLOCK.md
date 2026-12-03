# Exact quarter-power clock for the native odd AP blade

Under the original Wilson–Majorana AP transfer and proved near-pole strip, with \(\beta=4\log N\), \(|m|\le C/\beta\) and \(m\ge-.48/\beta\), take the [native axial-tree Clifford blade](ODD_NATIVE_AXIAL_TREE_AP_CLOCK_SUPPLIER.md) at \(L=\lfloor\beta^{1/4}\rfloor\). It obeys
\[
 C(t)=Z^{-1}\operatorname{Tr}(T^{N-t}O T^tO)\ge e^{-C_0t/L}
 \quad(0\le t\le N,\ t\text{ integer})
\]
for sufficiently large \(N\). This gives a uniform positive bound through \(c\beta^{1/4}\) and a polynomial lower bound at \(t=O(\beta^{1/4}\log\beta)\). The new step is a kinetic commutator estimate from the **weighted actual** angular moment, replacing a worst-case spin cutoff that lost a logarithm.

The previously constructed Hermitian and gauge-invariant \(O=iP_1P_2P_3\) satisfies \(O^2=1\). Its real bump-weighted orthonormal rows are transported along the simple monotone coordinate tree. Neighbor path discrepancies use at most \(CL\) conjugated elementary faces. In the native positive equal-time law, the one-face bound gives the same \(O(L^{-2}+L^2/\beta)\) covariant derivative mean square. Thus in the genuine AP norm replacing \(O'=F^{1/2}OF^{-1/2}\) by \(O\) costs \(O(|m|+L^{-1}+L/\sqrt\beta)\) at any split. This follows from the two equal-time bounds for \((O'-O)^\dagger(O'-O)\) and its reverse product and the log-convex positive spectral sum between the endpoints; no singular gauge-wise comparison is used.

## One omitted-link angular moment

Write \(A=vF\), \(T=A^{1/2}KA^{1/2}\), \(B=A^{1/2}T^{N-1}A^{1/2}\) and \(Z=\operatorname{Tr}(BK)\). Use the same one-step equal-copy pinning, marked degree-three coherent expansion and clipped normalization in the axial-tree supplier. With \(S\) the tree kinetic links, \(|S|=O(L^3)=o(\beta)\), they give for \(J\subseteq S\)
\[
 \operatorname{Tr}(BK_{J^c})\le C^{|J|}Z,\qquad
 \operatorname{Tr}(B O K_{J^c} O)\le C\beta^3 C^{|J|}Z.
\]
We additionally have, for \(i\in J\) and link spin label \(n_i/2\),
\[
 \operatorname{Tr}\big(B(n_i+1)^2 K_{J^c}\big)\le C\beta C^{|J|}Z .
\]
To see this, replace the \(i\)-th omitted identity by conjugacy-averaged right translation along a group geodesic \(h(\theta)\), leaving the other equal-copy pins and the AP/Gauss trace unchanged. The multiplier on spin \(n/2\) is \(\chi_{n/2}(h(\theta))/(n+1)\le1\); \(1\) minus this multiplier, divided by \(\theta^2\), tends to a positive constant times \(n(n+2)\). In a spectral sum with positive coefficients apply Fatou, so no finite Casimir trace is assumed in the differentiation.

For the pinned physical integral the second derivative from varying this one link is bounded below by \(-C\beta\) times the pinned good density at \(\theta=0\): the local Wilson log Hessian is \(O(\beta)\), the genuine good-fiber Pfaffian log Hessian is \(O(1)\) by its finite-rank and site Green formula, and the log derivative square is nonnegative. The good exterior is chosen for the entire compact pin fiber as in the omission proof. Its midpoint pin estimate gives \(C^{|J|}Z\). On bad exteriors the Pfaffian is a fixed-degree polynomial in the varied single link. The derivative cost there is controlled by finite-dimensional norm equivalence for its bounded degree (or the clipped cofactor bound) and bounded Wilson derivatives. Enclosing all fixed pins on this same failed exterior incurs at most a polynomial in \(\beta\) times \(e^{C\beta|J|}e^{-c\beta^2}Z\), which is negligible for \(|J|=o(\beta)\). Applying Fatou to the trace difference quotient and adding the unmarked identity trace proves the moment; \((n+1)^2=1+n(n+2)\).

## Depth-wise CAR bound

Set \(h=\beta^{-10}\), \(\Omega=\prod_{e\in S}[(1-h)K_e+hI]^{1/2}\), \(D_B=K_{S^c}^{1/2}B^{1/2}\). Expansion in omitted subsets gives \(\|\Omega D_B\|_{\rm HS}\le e^{Ch|S|/2}\sqrt Z\), and by the previous moment
\[
 \big\|(n_i+1)\Omega D_B\big\|_{\rm HS}\le C\sqrt{\beta Z}\,e^{Ch|S|/2}.
\]
For a term where \(i\notin J\) drop \(K_i\le I\) in the positive trace and use the moment for \(J\cup\{i\}\); all the corresponding link multipliers commute. Replacing the true kinetic square root by \(\Omega\) on \(D_B\) and on \(O D_B\) costs at most \(C\beta^{3/2}\sqrt{(e^{Ch|S|}-1)Z}\) in total, from the two omission estimates and \((\sqrt a-\sqrt b)^2\le a-b\) for \(a\ge b\).

For a real adjoint link multiplier \(R_e\), its spin shifts are bounded by two. Writing \(R'_e=\Omega R_e\Omega^{-1}\), the relative Bessel ratios for shifts by two are bounded by the ratios with \(h=0\) and one. For a downward ratio of square roots use
\[
 \sqrt{\lambda_{n-2}/\lambda_n}
 \le \sqrt{(1+2n/\beta)(1+2(n+1)/\beta)}
 \le 1+C(n+1)/\beta
\]
from the Bessel recurrence and consecutive-order monotonicity; the inverse bounds the upward deviation. Each shift of \(R'_e-R_e\), and of its adjoint, therefore has right-weighted norm \(C/\beta\) after division by \(n_i+1\); for the adjoint the label changes by at most two. The earlier uniform bound \(C\sqrt{\log\beta/\beta}\) still bounds the primed descendants in operator norm by \(C\mu\), for subtree bump mass \(\mu\), because \(L\sqrt{\log\beta/\beta}=o(1)\).

Expand a primed-minus-unprimed linear row by its first changed edge: unprimed prefix, changed \(R'_e-R_e\), primed descendant. At fixed depth, the prefixes are ordinary commuting real multiplication operators on shallower links, and the descendant supports in links and Clifford sites are disjoint. The cross anticommutators of the corresponding odd terms with each other's adjoints vanish exactly, including the prefixes. Each term and its adjoint cost at most \(C\mu_e\sqrt Z/\sqrt\beta\) in weighted HS norm with \(\Omega D_B\), by the number estimate and because the descendant commutes with the edge spin label. Squaring and summing for the symmetrized HS norm at one depth uses \(\sum_e\mu_e^2\le1\). Then summing over \(O(L)\) depths gives \(CL\sqrt Z/\sqrt\beta\). In the three-row blade telescope, bounded primed row factors acting to the right shift any \(n_i\) by at most six in total (each row uses simple tree paths), so they preserve the weighted number estimate up to an absolute constant. Equivalently decompose into finitely many spin bands, each of norm at most the operator norm, and commute the number weight through each bounded shift. This proves \(\|[\Omega,O]D_B\|_{\rm HS}\le C L \sqrt Z/\sqrt\beta\). Undoing both root replacements yields the same order for \([K_S^{1/2},O]D_B\).

In the mixed positive one-step expression, \(A^{-1/2}O'A^{1/2}=O\) and the normalized HS norm is \(\|K^{1/2}O B^{1/2}\|_{\rm HS}/\sqrt Z\). Its comparator with order \(O K^{1/2}\) is exactly one, since \(O^2=1\). The commutator bound and the real half-density restoration show \(C(1)\ge1-C/L\). Convexity of the log of the actual positive spectral sum with \(C(0)=1\) gives the stated bound. A higher power for this packet still needs both native transported-curvature cancellation and kinetic cancellation across tree depths; CAR orthogonality here is only between distinct branches at the same depth. In particular there is no result at physical separation \(N/3\) or on the tuned critical trajectory.
