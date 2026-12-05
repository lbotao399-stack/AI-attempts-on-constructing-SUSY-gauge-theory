# Exact original AP screening of separated odd rows in a small one-log Wilson mass window

This is a true compact original-law zero control for X3, not a result at the unknown tuned mass. It applies to the single AP Wilson–Majorana field with the actual Wilson plaquette weight, original physical clocks, gauge and spin seams, and \(\beta_N=4\log N\). Use \(E_W=\sum_p(1-\tfrac12\operatorname{tr}U_p)\), so the Wilson weight after omitting its field-independent factor is \(e^{-\beta_N E_W}\) (and \(S_W=4E_W\) in the standard \(e^{-S_W/g^2}\) convention). No replacement sign measure is used in the observable.

Fix two source families \(O_A,O_B\) of odd Grassmann orders, supported in separated time slabs \(A,B\), with original lattice cyclic separation \(d(A,B)\). Source gauge coefficients can be the actual finite clover, transport and ordered contact sums. Require uniformly bounded Grassmann order and bounded polynomial degree in each fundamental link quaternion, with polynomial total gauge-coefficient envelope \(L_N\); spatial sums of the literal gauge-invariant sources are allowed. Each word has its own entire assigned Grassmann parity before inserting both copied supports. Assume their complete original two-word raw integral \(Q\) is the oriented polynomial of the Wilson field, not an isolated nonpolynomial inverse contraction, and retain every term. In particular the literal \(S,T,\chi\) pairings and the complete localized cubic-Ward row paired with a distant odd probe are covered at separated clocks. The same statement holds for a fixed number of independent AP histories with the appropriate true partition product.

**Theorem.** For each fixed such source class, there are fixed positive constants \(\kappa,c,C\) such that for \(|m|\le\kappa/(1+\beta_N)\) and all sufficiently large admitted cutoffs, the full normalized absolute raw coefficient satisfies
\[
 \frac{1}{Z_{\rm AP}(m,\beta_N)}
   \int |Q(U)|\,e^{-\beta_N E_W(U)}\,dU
 \;\le\; C L_N (1+\beta_N)^r
       \exp[-c\,d(A,B)/(1+\beta_N)]
\]
where \(2r\) is the largest total Grassmann order of the insertion. Original fixed explicit physical normalization factors multiply this bound. For any separation proportional to \(N\), all polynomially rescaled such original signed odd correlations vanish. It does **not** say the actual tuned mass is in this small coefficient window, and it does not treat degrees or contact supports growing beyond the stated class.

1. Use the audited one-log localization estimate and its complete raw marked extension. There is one deterministic event \(\mathcal B=\{\lambda_{\min}(M_4^{\rm AP})\le 2\kappa_0/(1+\beta_N)\}\) for the original four-dimensional adjoint covariant Wilson Laplacian, with complement uniform accretivity
\[
 \operatorname{Re}\langle v,D_Wv\rangle\ge\eta\|v\|^2,\qquad
 \eta=\kappa_0/(2(1+\beta_N)),
\]
if \(|m|\le\kappa_0/(2(1+\beta_N))\). Its measure is at most \(\epsilon_N=e^{-c_0(1+\beta_N)^2}\) separately under the complete normalized \(|P|\) vacuum law and the complete normalized \(|Q|\) law. The latter holds because the same angular quota proof uses only a fixed per-link polynomial degree; repeated Haar pivots condition in the entire actual law, not an independent substitute. If \(Q\equiv0\) there is nothing to prove. The original vacuum satisfies \(Z_{\rm AP}/Z_{\rm abs}\ge1-2\epsilon_N\).

2. On \(\mathcal B^c\), any two sites or subspaces separated in the original torus metric satisfy a Combes–Thomas estimate for the complete actual AP inverse. Let \(f(x)=d(x,B)\), using shortest cyclic distance (or distance in the full periodic nearest-neighbor graph, bounded by one across every edge, including the AP cut). For multiplication \(M_\rho=e^{\rho f}\),
\[
 \|M_\rho D_W M_\rho^{-1}-D_W\|
  \le C_0(e^\rho-1).
\]
The constant is independent of volume and link field: the operator is nearest-neighbor with bounded unitary adjoint color transports, fixed Wilson/Clifford matrices, and the original AP unit signs on crossing hops. This is a norm estimate by summing the eight directional hopping norms; neither AP arc was removed. Pick \(\rho=c_1\eta\) small so that this perturbation is at most \(\eta/2\). The accretivity inverse bound and Neumann series for the conjugated matrix then give \(\|\mathbf{1}_A D_W^{-1}\mathbf{1}_B\|\le 2\eta^{-1}e^{-\rho d(A,B)}\). The same estimate holds for the physical skew covariance (the local fixed charge matrix does not move support), with whichever orientation is needed. Other inverse blocks have norm at most \(C\eta^{-1}\).

3. In the full Gaussian complementary-minor representation on \(\mathcal B^c\), each Wick pairing of two odd monomials must contain a pairing from \(A\) to \(B\): pairing internally on both halves would require even cardinalities. Thus after multiplying by the true oriented Pfaffian and summing the finite ordered Grassmann contraction,
\[
 |Q|\mathbf{1}_{\mathcal B^c}
 \le |P|\, C L_N(1+\beta_N)^r e^{-c\,d(A,B)/(1+\beta_N)}.
\]
There is no pointwise inverse estimate on \(\mathcal B\) and no arbitrary dropping of complete contact terms. The same combinatorial argument covers local contact-subtracted words as long as each slab word remains odd and all resulting terms stay within that slab's assigned support.

4. Integrating with the actual Wilson weight and using the rare event under the insertion's **own** absolute raw law gives
\[
 (1-\epsilon_N)\int |Q|e^{-\beta_N E_W}
 \le \int_{\mathcal B^c}|Q|e^{-\beta_N E_W}
 \le C L_N(1+\beta_N)^r e^{-c\,d/(1+\beta_N)} Z_{\rm abs}.
\]
Divide by \(Z_{\rm AP}\ge(1-2\epsilon_N)Z_{\rm abs}\). This avoids an additive \(\exp[-c(\log N)^2]\) error that would be larger than the separated scale: the marked measure's own tail allows a multiplicative absorption. For \(d\ge c_2N\) this is genuine \(\mathrm{poly}(N,\beta_N)e^{-c_3 N/(1+\beta_N)}\) screening in the original partition units, much stronger than simply bounding wrong-sign error on the vacuum normalization. It rules out qualifying separated odd current transport inside the proved small one-log coefficient band with ordinary polynomial normalization, not outside that band or in an artificially rescaled exponential current. It does not score a nonzero X3 gate.


## Original response derivatives and true contact normalization

Any fixed number of \(\partial_\beta\) derivatives inserts the original scalar \(E_W\), plus the explicit derivatives of the declared sources; \(E_W\) is polynomial with fixed per-link degree and at most polynomial amplitude. No Wick parity is changed. A fixed number of \(\partial_m\) derivatives of the original unnormalized measure inserts true local even gluino bilinears \(\lambda(x)^T C\lambda(x)\), summed over actual sites. In each complete Wick matching, collapse each endpoint word to a vertex \(A,B\) and each mass bilinear to its actual site vertex. Only \(A,B\) have odd external edge degree, since internal contractions use two coordinates; the two therefore lie in the same matching component. A simple path connects them through some mass vertices. Every mass vertex on the path is at its stated single site, so the sum of its actual AP distances is at least \(d(A,B)\). Apply the exact same CT factor to each pairing along that path and multiply; all other pairings carry only the inverse-norm bound. Multiple explicit mass derivatives of a local defect can likewise be retained if the corresponding support and parity are retained; bounded-range additional true vertices can only subtract \(O(1)\) from the path-length bound. This is not an instruction to differentiate a spurious isolated inverse term at a Pfaffian zero.

The resulting raw differentiated amplitudes are still complete fixed-insertion-degree polynomials with polynomial sums in the original real law. Apply the same insertion-specific rare-event absorption to each derivative. The corresponding nonseparated vacuum derivative ratios are polynomially bounded by the marked amplification estimate. Quotient differentiation therefore gives the same separated exponential decay up to polynomial factors for every fixed-order original normalized mass/coupling response, with all vacuum normalization derivatives included. Absolute estimates for different fixed histories are obtained under the stated product thermal law, not by imposing the same background.

For the literal magnetic \(F_{12}\) AP CAR-tested source, the separate exact one-log contact result gives its actual equal-time contact \(C_{00}(0)\gtrsim(1+\beta_N)^{-1}\) with the same physical spatial normalization. Thus normalizing this particular separated reader by its *true* contact rather than a bare scale still yields a polynomial factor times \(\exp[-cN/(1+\beta_N)]\) at a macroscopic clock. There is no such contact lower bound here for an arbitrary electric/magnetic signed row. Fixing this literal contact does not make a zero screen into a positive X3 witness.


At every nonnegative bare mass in a fixed compact interval the same conclusion holds without the small upper mass restriction. The deterministic Rayleigh bad event and its own-\(|Q|\) concentration use only the local degree bound, uniform in all polynomial coefficients in \(m\). On its complement the accretive gap is at least \(m+\kappa_0/(1+\beta_N)\). The original Pfaffian is nonnegative throughout \(m\ge0\) by the original AP oriented massive continuation, so \(Z_{\rm AP}=Z_{\rm abs}\) there. All steps give the same uniform screen, with a stronger damping rate when the positive mass is held away from zero. Consequently a candidate sequence with a nonvanishing polynomially rescaled separated literal odd signal in a fixed compact bare-mass range must eventually lie below the upper edge of the excluded negative band, \(m_N<-\kappa_0/[2(1+\beta_N)]\), on whichever cofinal cutoffs exhibit that signal. This is a necessary direction and size for the additive bare-mass shift, not an existence or tuning statement.
