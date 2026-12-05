# Thermal-size lower bound on the actual massless overlap partition, and global flat-tube rarity

This gives a sharp scope limitation on the use of globally small flat-tube charts for the original compact **massless one-copy adjoint overlap** along the physical logarithmic bare law. It removes the earlier need to put every fine link within \(O(N^{-1})\) of identity to lower-bound the partition. It does not establish the sign of any reflected form at finite coupling, control relative probabilities under arbitrary normalized marked laws, or rule out a genuinely multiscale (locally thermal, not globally flat) argument.

Work in the original periodic compact \(SU(2)\) links, untwisted center sector, spatial-periodic physical AP-time Majorana operator, with dimensionless overlap \(D=(1+\mathrm{chir}\,\mathrm{sgn}(H))/2\) in the donor convention. Let \(V=N^4\), \(n=3V+1\), \(\beta=4\log N/K\) for fixed \(K>0\), and \(E_W=\sum_p(1-\operatorname{Tr}U_p/2)\). Remove the constant Wilson factor globally from numerator and denominator. Write \(Z_N\) for the physical normalized-Haar integral of \(\operatorname{Pf}(CD)\,\prod_p w(U_p)e^{-\beta E_W}\) in the original fixed orientation.

**Proposition.** With constants independent of the cutoff,
\[
 Z_N\ge \exp(-C V)\,(c/\sqrt{\beta})^{3n}.
\]
Let \(\mathcal T_r\) denote the set of based-tree representatives within distance \(r\) in the supremum of linkwise physical matrix norms from some exactly flat representative (including every commuting flat holonomy). For any sufficiently small \(r\),
\[
 \mathbb P_{\mathrm{phys}}(\mathcal T_r)
   \le r^{-12}\,\exp(C V)\,(C\sqrt{\beta}\,r)^{3n}.
\]
In particular any sequence \(r=o(\beta^{-1/2})\) is exponentially suppressed in volume with rate tending to infinity, and a sufficiently small fixed constant times \(\beta^{-1/2}\) is already exponentially rare. The tube uses an explicit axial rooted tree gauge; a claim in an arbitrary unrooted link-distance would require controlling the change-of-gauge geometry.

## 1. Actual based-tree representation and a thermal integration cube

Choose the usual nonwrapping axial rooted spanning tree of all \(N^4\) lattice sites. Haar factorization by recursive site frames makes the gauge-invariant integrand an integral over precisely \(n\) genuine independent free links, with all tree links set to identity. Adjoints of these gauge transformations have real determinant one, hence preserve the fixed Pfaffian orientation and the AP spin seam. This is the same normalized Haar law, not any new gauge action.

For each free link write \(U_e=\exp X_e\) using real \(su(2)\) Cartesian coordinates in a fixed small cube. Let \(\rho=c_0/\sqrt\beta\), let \(\mathcal C_\rho\subset\mathbb R^{3n}\) be the product cube \(|(X_e)_j|\le\rho\), and restrict there. Every actual plaquette is at distance \(O(\rho)\) from identity; hence \(E_W\le C V\rho^2\). The true cutoff factor \(w(U_p)\) is uniformly bounded below by a fixed positive number on these plaquettes, by continuity and \(w(I)>0\) (choose \(c_0\) and the finite initial threshold accordingly). Haar Jacobians in these genuine chart variables are bounded below per link by a fixed constant. These contributions cost at most an overall \(\exp(-CV)\) at thermal radius; no condition about an overlap physical eigenvalue being nonzero at all these configurations is imposed.

## 2. One analytic radial dilation supplies the true massless Pf integral

Fix any \(X\in\mathcal C_\rho\) and set \(U_e(t)=\exp(t X_e)\) for complex \(t\), with tree links still identity. Continue backward adjoint hops by the complex matrix inverse rather than conjugating the complex parameter. The resulting finite donor matrix \(H(tX)\) is holomorphic, and \(\|H(tX)-H(0)\|\le C |t|\rho\) on a disk \(|t|\le R_0/\rho\) with sufficiently small fixed \(R_0>0\). The estimate is volume-independent: sum the finitely many directed unitary shift-block perturbation norms, each controlled by the supremum of the local analytic link deviation. At the free background the donor \(H(0)\) has a fixed gap bounded away from zero; its two spectral components stay separated by fixed resolvent contours under this uniform perturbation. Riesz calculus gives a holomorphic sign operator of bounded norm on the disk, agreeing with the genuine real donor sign on the real section. Hence the complete analytic massless Pfaffian \(F_X(t)=\operatorname{Pf}(C D(tX))\) has \(|F_X(t)|\le e^{C_1V}\) there. This follows from the uniform operator determinant bound of the \(12V\)-dimensional matrix and uses no lower bound for the physical massless singular values away from zero. Skewness continues holomorphically from the real axis; equivalently define the polynomial of its skew entries, using the exact real identity.

At \(t=0\), \(F_X(0)=P_0>0\) is independent of \(X\) and satisfies \(P_0\ge e^{-C_2V}\). The genuine free AP overlap symbol has only its simple physical zero at vanishing full momentum, and each spin singular value has lower bound \(c\min(1,|p|)\) on the centered Brillouin zone. This follows directly from the free Clifford symbol: \(\sigma(D)^2=(1+B/E)/2\), its actual small-momentum expansion is \(|p|^2/4+O(|p|^4)\), and the potential doubler corners have \(B>0\) and no zero. AP removes the point \(p=0\). Dyadic counting in four dimensions bounds the sum of the negative log singular values by \(CV\) (for \(2^{-k}\ge c/N\), at most \(CV\,2^{-4k}\) momenta, and no finer shells). The original positive orientation at free \(m>0\) continues to the invertible AP \(m=0\). For real \(t\in[0,1]\), \(F_X(t)\ge0\) exactly under the original massless sign law, including zeros.

Take the Taylor polynomial \(p_X(t)\) of degree \(D=\lceil C_3 V/\log\beta\rceil\). Cauchy's coefficient bounds in the above disk, now of radius \(\asymp\sqrt\beta\), give on the closed real interval \([0,1]\)
\[
 \sup|F_X-p_X|\le e^{C_1V} (C_4/\sqrt\beta)^{D+1}.
\]
For every (even complex-coefficient) polynomial of degree \(D\), evaluation at zero is bounded by \(C_5^{D+1}\) times its \(L^1\) norm on \([1/2,1]\). One direct proof expands in Legendre polynomials on that interval: coefficients are bounded by their uniform interval norms times the weighted \(L^1\) norm, and evaluation at 0 (the affine coordinate \(-3\)) costs at most \(C^j\) at degree \(j\), by the three-term recurrence; summing the \(D+1\) terms is exponential only in \(D\). Since \(p_X(0)=P_0\), choose \(C_3\) large and a fixed lower threshold for \(\beta\) to make the displayed Taylor error at most half \(C_5^{-(D+1)}P_0\), uniformly in \(X\). Then the true real nonnegative function satisfies
\[
 \int_{1/2}^1 F_X(t)\,dt\ge \tfrac12 C_5^{-(D+1)}P_0\ge e^{-C_6V}.
\]
The crucial bound comes from one common complex dilation and its degree \(O(V/\log\beta)\), not assuming bounded local polynomial degree for the nonlocal overlap Pfaffian, and not shrinking every physical real link until the massless AP operator is pointwise gapped.

Integrate this lower bound over the full cube \(\mathcal C_\rho\). At each real \(t\in[1/2,1]\) the change of variables \(Y=tX\) maps into the same cube and costs at most \(2^{3n}\). Nonnegativity of the genuine Pfaffian on the real cube therefore gives
\[
 \int_{\mathcal C_\rho} \operatorname{Pf}(CD(Y))\,dY
    \ge e^{-C_7V}(2\rho)^{3n}.
\]
This uses no variable-dependent contour choice on real gauge fields and no integration over analytically continued conductance. Combine with the actual local Haar/collar/Wilson lower factors above to get the proposition for \(Z_N\).

## 3. Rarity of a globally subthermal flat tube

Each exactly flat rooted representative has all nonwrapping links identity and wrapping links repeated copies of four commuting holonomies. This is the exact flat path identity of the axial based tree: contractible transports agree, and the four generators determine unambiguously all noncontractible cycles. A net for all four holonomies in \(SU(2)^4\), even without enforcing commutativity at the net centers, has \(O(r^{-12})\) points at scale \(r\) in linkwise matrix norm. With product normalized Haar over all \(n\) free links, the measure of each radius-\(Cr\) product tube is at most \((C'r^3)^n\). Its actual Wilson and bump-convolution factors are at most one in the chosen constant-free normalization. The actual vacuum Pfaffian is nonnegative and at most one (\(\|D\|\le1\)), so the corresponding *physical probability* upper bound follows immediately after dividing by the proven thermal lower bound.

The same upper bound multiplied by a fixed source coefficient envelope applies to the *absolute original partition-normalized mass of a bounded complete marked source inside this tube*. Indeed \(\|D\|\le1\) bounds the actual Pf complementary coefficients pointwise by the specified exterior row Gram norms, even at massless zeros. This is not a probability bound under a new normalized marked measure whose total mass might be smaller than its signed vacuum scale; that requires a separate actual moment comparison. The result demonstrates that a proof relying on global flat-tube dominance cannot reach the physical logarithmic law by merely improving a polynomial tube radius to \(o(\beta^{-1/2})\). It does not decide full mixed RP or any score gate.


## Matching leading thermal pressure and actual \(O(V/\beta)\) action law

There is also a matching upper pressure bound at this logarithmic trajectory. Use the genuine rooted spanning tree consisting of all nonwrapping temporal links at each spatial site, plus a spatial tree on time slice zero. In this gauge the selected temporal-spatial plaquette joining slices \(t-1,t\), for \(1\le t<N\), has Wilson energy \(1-\operatorname{tr}(U_i(\mathbf x,t)U_i(\mathbf x,t-1)^{-1})/2\). Ignore all other nonnegative plaquette terms for an upper bound, including the AP-crossing spatial-temporal gauge seam; the gauge links are still periodic and the ignored factors are not altered in the original measure. For each directed spatial link at each \(t\ge1\), integrate the last time slice backwards by Haar invariance. Each conditional integral is exactly the one-link radial Wilson kernel
\[
 L(\beta')=\int_{SU(2)} e^{-\beta'(1-\operatorname{tr}U/2)}\,dU
       \le C(1+\beta')^{-3/2}
\]
for any \(\beta'\ge0\), by the angle Haar density proportional to \(\sin^2\theta\) and \(1-\cos\theta\ge c\theta^2\). There are \(3(N-1)N^3\) such genuine free link integrations; all remaining normalized Haar variables cost at most one. Thus
\[
 Z_{\rm pure}(\beta')\le
       [C(1+\beta')^{-3/2}]^{3(N-1)N^3}.
\]
For \(\beta'=\beta\) or \(\beta/2\) on the prescribed logarithmic family, this is \(\le e^{C V}\beta^{-3n/2}\), since the number of free links not counted is \(O(N^3)\) and \(N^3\log(1+\beta)=O(V)\). Because \(0\le\operatorname{Pf}(CD)\le1\), \(0\le w\le1\) fieldwise, the same upper bound applies to the original compact massless \(Z_N\). The thermal cube lower proved above consequently pins
\[
 \log Z_N=-\tfrac32(3V+1)\log\beta+O(V).
\]
This is a bound on the original gauge-fixed physical partition with its field-independent Wilson constant removed, not an equality of continuum free energies.

Furthermore the exact original compact law satisfies, for all fixed sufficiently large \(A\),
\[
 \mathbb P_{\rm phys}\{E_W\ge A V/\beta\}
 \le \frac{e^{-AV/2}Z_{\rm pure}(\beta/2)}{Z_N}
 \le \exp[-(A/2-C)V].
\]
The same total physical partition-normalized **absolute raw** mass of a fixed-degree complete marked polynomial has this bound times its genuine polynomial source envelope, because its Pf complementary minors are bounded under the original overlap norm. This does not assert that the normalized \(|Q|\) law has the bound unless its own total absolute integral is compared. The action tail is fully global, with critical bare AP \(m=0\); it controls average compact plaquette roughness but does not supply the spatial correlation, exact centered Ward response, or signed current needed for the interacting continuum.


## Genuine terminal top-source law (probability, not only absolute mass in vacuum units)

The same radial argument applies to the actual positive top-source probability used in [the original C14 terminal criterion](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f5a70c8095f2c7d8b055e1ace2926872500021e4/n1/research/overlap_adjoint_20261205/terminal_spectral_probability.md) at fixed terminal physical resolution. Let the actual gauge-dependent coisometry after physical block size \(b\) be \(Q_b\), \(P_b=Q_b^\dagger Q_b\), retaining \(r\) terminal coordinates fixed as \(N\) grows. Its positive top coefficient is
\[
 T_b(U)=c_b^{r/2}\operatorname{Pf}\!\left(C[D(U)+\tau P_b(U)]\right),\quad
 c_b=(1-b^{-1})/2,\quad \tau=(bc_b)^{-1}.
\]
Use the original block paths (length at most \(C N\), since the nested geometric sizes sum to \(O(b)\)), original scalar normalization, and no additional mass in the underlying physical law. The published physical comparison gives \(0\le T_b(U)\le1\) on the original real collar, including all saturation sectors. This also follows from rank-\(r\) singular-value minimax: outside \(r\) directions \(D+\tau P_b\) contributes at most one, and the largest \(r\) singular values contribute at most \((1+\tau)^{r/2}\) to Pfaffian modulus; \(c_b(1+\tau)=(1+b^{-1})/2\le1\).

For the single complex fine-field dilation of section 2, continue all block path transports by analytic adjoint exponentials, using inverse for reversed edges. On the original real locus the gauge part of \(Q_b\) is in the real adjoint basis; continue the true \(P_b\) analytically by \(Q_b(t)^TQ_b(t)\). The spin-block identity makes this the correct \(C\)-compatible skew insertion. The analytic Euclidean norm is bounded by \(e^{C N}\) on the same uniform donor disk by multiplying the genuine path factors at most \(CN\) times (allowed polynomial dimensions are absorbed). The shift still has **rank at most \(r\)** for every complex \(t\). Hence
\[
 |T_b(tX)|\le e^{C V+C r N}\le e^{C' V}
\]
using rank-perturbation minimax and the same uniformly bounded analytic donor \(D(tX)\), without asking that long complex transports be uniformly bounded. This rank argument is essential; an operator norm bound on all of \(D+\tau P_b\) used at every dimension would lose the thermal lower pressure.

At \(t=0\), the true free AP \(D\) is invertible and \(\operatorname{Re}D^{-1}\ge0\). The usual determinant compression along a real positive local shift \(\tau P_b\) has modulus at least one (strictly accretive \(I+\tau P_b D^{-1}P_b\) on the range; determinant singular values all at least one). The oriented Pfaffian is continuously positive there; hence \(T_b(0)\ge c_b^{r/2}\operatorname{Pf}(CD(0))\ge e^{-C V}\). The true real-source top coefficient is nonnegative, not divided by the unmarked vacuum. The same Taylor–Legendre and real cube argument applies with \(F_X(t)\) replaced by this \(T_b(tX)\).

Consequently the **actual top-source total** \(Z_{T_b}=\int T_b\prod_p w\,e^{-\beta E_W}\,dU\) has the same lower \(e^{-CV}(c/\sqrt\beta)^{3n}\) and matching pressure. The normalized true top-source law therefore also has the stated exponential action tail and globally subthermal flat-tube rarity, now as a probability in its own normalization. This does **not** establish bounded \(Z_{T_b}/Z_N\): their pressures both have an independent unknown \(O(V)\) term, which can still give an exponentially large ratio. Nor does it prove positive terminal \(s_{\min}\) probability, the actual C14 gate. It rules out proving that gate by treating globally subthermal configurations as typical even under the true separately normalized terminal top-source measure.
