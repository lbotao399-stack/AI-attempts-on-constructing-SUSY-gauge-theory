# B08.5: actual separated physical bulk reduces to one smooth radial pressure excess

December 6, 2026. Original prescribed AP massless adjoint overlap \(D\), true terminal \(Q\), \(P=Q^\dagger Q\), \(\alpha\asymp b^{-1}\), \(b\asymp N\), and \(A=D+\alpha P\). The genuine conditional or unconditional gauge law is \(W p_A\,d\mu_g/Z_A\). The previous literal doubled physical mass computation reduces the broad raw second scalar derivative to dimension-free \(D_2(A)\) terms plus the actual one-pair-removed separated Hilbert--Schmidt product. This note localizes the latter at the true physical spectral scale and gives an exact positive pressure excess supplier. It does not establish the needed normalized pressure estimate.

## A physical-width polynomial split with no near-flat field, nor a logarithmic cutoff loss

Write \(H=\Gamma A\), \(H_0=\Gamma D\), self-adjoint on the same actual AP history, so \(H-H_0=\alpha\Gamma P\) has rank \(r=\operatorname{rank}Q\) fixed at fixed terminal resolution. For original regular fields take \(P_1\) a lowest-\(|\lambda|\) eigen Kramers pair of \(H\), and write \(H_R^{-1}=H^{-1}(I-P_1)\). Then \(S_R=H_R^{-1}\Gamma\) is a valid one-pair-removed inverse of \(A\) for the preceding raw cancellation: \(S_1 C^{-1}=\lambda^{-1}P_1(C\Gamma)^{-1}\) is skew because \(P_1\) respects the quaternionic charge of the Hermitian \(H\). If needed choose an invariant minimum sign and average equivariantly over the tie eigenspace. The estimates below do not depend on the choice. Let \(g_j=b\,|\lambda_j(H)|\) with Kramers multiplicities counted once and ordered increasingly. Exact nulls are treated below.

Fix \(R>2\max(\|H\|,\|H_0\|)\) independent of \(b\), and a fixed integer \(q\ge1\). For \(M\ge2\) define the even bounded Fejér polynomial
\[
 \pi_M(x)=
 \left[\frac{\sin(M\arcsin(x/R))}{M(x/R)}\right]^2,\qquad
 F_{M,q}(x)=\frac{1-\pi_M(x)^q}{x}.
\]
At zero use the continuous value. The square ratio is a polynomial in \(1-2(x/R)^2\) of degree \(M-1\), so \(F_{M,q}\) is a polynomial of degree \(O(qM)\). The usual Fejér cosine average gives \(0\le\pi_M\le1\) and
\[
 \pi_M(x)\le\min\{1,(R/(M|x|))^2\},\qquad
 \sup_{[-R,R]}|F_{M,q}|\le C_q M .
\]
For the second bound use \(1-\pi_M^q=O_q(M^2 x^2)\) near zero, and \(0\le1-\pi_M^q\le1\) elsewhere. Bernstein's derivative estimate on the interval strictly containing the spectra gives \(\sup_{|x|\le R/2}|F_{M,q}'(x)|\le C_q M^2\).

Now split the actual inverse exactly:
\[
 S_R=\big[F_{M,q}(H)(I-P_1)+ H_R^{-1}\pi_M(H)^q\big]\Gamma .
\]
The second term is an actual same-history physical spectral window. In the first term replace \(F_{M,q}(H)\) by \(F_{M,q}(H_0)\) **only after keeping the following rigorously bounded two errors**. For self-adjoint \(H,H_0\), the exact divided difference in their two orthonormal eigenbases gives
\[
 \|F_{M,q}(H)-F_{M,q}(H_0)\|_{\rm HS}
 \le C_q M^2\|H-H_0\|_{\rm HS}
 \le C_q M^2\alpha\sqrt r .
\]
This keeps the actual terminal contact, even though it connects sites across a whole coarse cell; one does not multiply its rank by the polynomial degree. Also \(\|F_{M,q}(H)P_1\|_{\rm HS}\le C_q M\). These are unconditional actual-field estimates.

The remaining bare polynomial \(F_{M,q}(H_0)\) has a physically separated exponentially small block at suitable \(M\). In a physical two-region test write the actual fine supports as \(X,Y\), with \(d(X,Y)\ge d_* b\) in the periodic spatial-time lattice distance, \(d_*>0\). The admitted-overlap exponential kernel gives \(\|e^{a\ell}H_0e^{-a\ell}-H_0\|\le C a\) for small fixed \(a>0\) and \(\ell\) any 1-Lipschitz distance, including distance to \(Y\). On a Bernstein ellipse for \([-R,R]\) of parameter \(e^{c a}\) with \(c\) suitably large, the distance to the centered true spectrum of \(H_0\) is at least \(2Ca\), so the conjugated resolvent is \(O(a^{-1})\) there. For any polynomial of degree \(m\), the elementary Joukowsky maximum modulus bound on this contour is its \([-R,R]\) supremum times \(e^{c a m}\). The polynomial Cauchy integral therefore bounds
\[
 \|\mathbf1_X F_{M,q}(H_0)\mathbf1_Y\|_{\rm HS}
 \le C_{a,q} M\sqrt{\mathcal V}\,
           \exp(-a\,d(X,Y)+C a qM).
\]
This uses genuine original gauge locality, not any reference thermal field or ensemble. Set \(M=\lfloor\delta b\rfloor\) with fixed sufficiently small \(\delta>0\) compared to \(d_*,q\). Then even the dimension prefactor is killed by \(e^{-c b}\). With broad literal physical profiles \(f,g\) supported in \(X,Y\) and \(\|f\|_\infty,\|g\|_\infty=O(1/b)\), the terminal-contact error above and omitted \(P_1\) hard piece cost respectively \(O(\delta^2)\) and \(O(\delta)\) in each weighted separated Hilbert--Schmidt norm; these statements are uniform in the original field. Identity \(I\) does not contribute across disjoint supports.

Thus the missing separated bulk pressure is bounded by an \(O(\delta^2)\) additive term plus a constant times the true same-gauge expectation of
\[
 U_{\rm soft}(A)
 :=\sum_{j\ge2}g_j^{-2}\pi_M(\lambda_j(H))^{2q}.
\]
The estimate still works with the sharper genuinely localized spectral blocks instead of this global Hilbert--Schmidt upper. No low count or matter propagation is inferred by this split. Unlike a crude massive Combes--Thomas cutoff, the remaining \(g_j\) range is \(O_\delta(1)\) with an explicit algebraic tail, not \(O(\log b)\).

## A single actual positive radial excess pays the entire remaining spectral supplier

Let \(w(s)=(1+\delta^2 b^2 s^2/R^2)^{-2q}\). For \(M=\lfloor\delta b\rfloor\ge\delta b/2\), \(\pi_M(s)^{2q}\le C_q w(s)\) uniformly. Put \(u_j=g_j^{-2}w(|\lambda_j|)\), decreasing as \(j\) increases. Radially shift the **actual** original Hermitian pivot eigenspaces, preserving each sign and Kramers pairing, to absolute eigenvalue
\[
 G(s)=\sqrt{s^2+b^{-2}w(s)} .
\]
This is only a diagnostic spectral pressure; on exact zeros use either sign on each null Kramers pair since the nonnegative estimating Pf is determined by its absolute eigenvalues. Write \(p_{\rm rad}(A)=\prod_{j\ {\rm paired}} G(|\lambda_j|)\), and \(Z_{\rm rad}(A)=\int W p_{\rm rad}(A)\,d\mu_g\) on the **original** gauge domain. On a regular original field,
\[
 \frac{p_{\rm rad}(A)}{p_A}=\prod_j (1+u_j)^{1/2}.
\]
Let \(U=\sum_{j\ge2}u_j\). Since \(u_1\ge u_j\), the second elementary symmetric term of the full product is at least \(U^2/2\): the pairs among \(j\ge2\) contribute \((U^2-\sum_{j\ge2}u_j^2)/2\), and \(u_1U\ge\sum_{j\ge2}u_j^2\). Thus
\[
 \prod_j(1+u_j)\ge 1+U+\tfrac12 U^2 \ge (1+U/2)^2,\qquad
 p_A U_{\rm soft}(A)\le C_q\,[p_{\rm rad}(A)-p_A].
\]
Crucially the first singular pair helps pay the **positive excess** but never occurs in \(U\). There is no claim that the original \(g_1^{-2}\) moment is finite. This inequality holds as an upper limit for the actual raw one-deflated separated term on singular fields using the original \(A+\varepsilon\Pi_0\) comparison, with \(\Pi_0\) its true reducing kernel. For three or more original null pairs the true raw two-mark coefficient vanishes; for one the separated residue vanishes; for two the remaining finite raw residue is covered by the continuous radial pressure. At each of these limits the continued matrix is Hermitian after \(\Gamma\) multiplication and charge-compatible. All \(p_{\rm rad}\) values are defined at zero by their finite product; no division by \(p_A=0\) is made.

Consequently the true normalized separated bulk is at most
\[
 C\delta^2+C_q\big[Z_{\rm rad}(A)/Z_A-1\big]+O(e^{-c b}),
\]
with the actual common profile amplitude constants. Boundedness of the last excess is sufficient for boundedness; smallness in an appropriate double limit would give a small-error bound. No claim about that amplitude or joint signed cancellation is made.

## This smoothing changes no hard bulk pressure at the old artificial-mass scale

The radial function can be estimated using only the actual bare spectral smoothing. With \(\delta\) small enough in terms of \(q,R\), \(G(s)\) is increasing and \(1\)-Lipschitz for \(s\ge0\), with \(G(0)=1/b\); directly,
\(G'(s)=\frac{s}{G(s)}[1-\frac{2q\delta^2}{R^2}(1+\delta^2b^2s^2/R^2)^{-2q-1}]\).
Consequently \(\log G\) is \(b\)-Lipschitz. The singular-value trace-norm perturbation inequality for actual \(A-D=\alpha P\) shows
\[
 |\log p_{\rm rad}(A)-\log p_{\rm rad}(D)|\le \tfrac b2\|A-D\|_1 \le C r .
\]
Pair multiplicity accounts for the \(1/2\). This includes actual exact zeros and requires no low capture angle. On the bare normal field the comparison is itself a positive compatible estimating Pf:
\[
 p_{\rm rad}(D)=p\big(D+m(|D|)\big),\qquad
 m(s)=\sqrt{s^4+b^{-2}w(s)}-s^2 .
\]
The actual \(|D|\) commutes with the charge and chirality, and the displayed nonnegative \(m\) yields \(\sigma(D+m)^2=s^2+2ms^2+m^2=G(s)^2\) by the GW circle. For modes with singular value bounded below by any fixed constant, the total bare radial correction to the log term is \(O_\delta(V b^{-2-4q})=o(1)\) for \(q\ge1\); there is no \(e^{cN^2}\) artificial all-mode mass penalty. This constant-factor comparison suffices if bounding the separated term, but it does **not** turn any small bare radial excess into a small original-pivot one; the preceding exact original-pivot excess is the object needed for smallness.

No true normalized radial partition ratio or its desired excess bound is established. In particular the open issue is the physical-scale integrated spectral pressure on the original law (or a sharper genuinely localized substitute), not absence of the mixed contact or ultraviolet locality. No B08.5 closure or score change.


## A weaker first-moment alternative under the earlier actual cluster law

The radial pressure comparison is exact and convenient, but an exponentially integrable spectral count is not intrinsically required for boundedness. Fix the earlier actual bare cluster cutoff \(h>0\) and its true positive estimating \(B_h=D+(h+b\alpha)\mathbf1_{[0,h/b]}(|D|)/b\). Put \(d=\dim_\mathbb C E_h\), \(r_E=\operatorname{rank}(Q|_{E_h})\), \(\rho=h/(h+b\alpha)<1\). Let \(v(g)=g^{-2}(1+(\delta g/R)^2)^{-2q}\), decreasing. The number of actual pivot Kramers pairs \(g_j(A)\le h\) is at most \((d+r)/2\) by the genuine rank of \(A-D\). Hence
\[
 p_A\!\!\sum_{j\ge2,\ g_j(A)\le h}\!\!v(g_j(A))
 \le \frac{d+r}{2}\,D_2(A)
 \le C_h p_{B_h},
\]
where the prior surplus factor \(\rho^{(d-r_E-4)_+/2}\) absorbs \(d+r\); the inequality keeps a nonnegative limiting upper bound at the raw regularization zeros. For the tail \(g_j(A)>h\), at most \((d+r)/2\) terms cannot be matched to an earlier bare nonzero slot \(g_i(D)>h\); each unmatched term costs \(v(h)\). The others are bounded by \(v(g_i(D))\) using paired singular-value interlacing and monotonicity of \(v\). The ordinary true bound \(p_A/p_{B_h}\le C_h\rho^{(d-r_E)/2}\) again absorbs the unmatched number. Therefore
\[
 \int W p_A\,U_{\rm soft}(A)\,d\mu_g
 \le C_{h,\delta,q}\, Z_{B_h}
 \left[1+
   \mathbb E_{B_h}\sum_{i:g_i(D)>h}v(g_i(D))
 \right].
\]
This alternative only requires a first weighted bare spectral tail moment under the **actual same-cluster estimating law** and relative \(Z_{B_h}/Z_A\), no exponential moment. Fixed-dimensional hard bulk \(g_i(D)\gtrsim b\) is harmless by the denominator's rapid decay; the genuine intermediate spectrum above physical \(h\) is still unproved. The surplus estimate here uses the full cluster estimating contact, not the finite-floor law without its surplus suppression.

The diagnostic parameter \(\delta\) can be chosen small and fixed to reach a given positive physical separation. Neither upper route should be read as a promise that the global radial pressure becomes small when \(\delta\) tends to zero: making \(\delta\) smaller widens the soft diagnostic band. The purpose is a bounded true normalized pressure (or independent more localized cancellation), not a volume-free vanishing absolute Green square.

The exact verifier replays 77,176 physical-window Fejér, noncommuting divided-difference, and radial excess algebra checks.
