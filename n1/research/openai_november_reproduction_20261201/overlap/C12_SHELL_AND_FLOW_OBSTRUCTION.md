# C12: first-lift local shell comparison and fine-chart obstruction on the actual overlap collar

Scope: actual adjoint-overlap keeper at main a905311 and its actual physical first block (C01 and C02 packets); never Wilson–Majorana pressure or a new coarse overlap operator. Let \(V=|\Lambda|\), \(V_c=V/81\), \(0\le m\le1\), \(L_U=D_m(U)+Q_U^TQ_U\), and \(c_*>0\) be the uniform real accretivity of this actual lift on the whole closed admissible support. One may use \(c_*=1/360000\) without its refinement. The original AP seam is fixed. The microscopic overlap itself can have arbitrarily many zero modes. There is no division by its physical vacuum Pfaffian.

## 1. Endpoint comparison without a connecting admissible path

For two admitted endpoints \(U,U'\), put \(d_e=\|\operatorname{Ad}U_e-\operatorname{Ad}U'_e\|\). The donor Wilson hop on one link splits with orthogonal rank-2 spin projectors; the two affected directions of that link contribute at most \(6d_e\) each in trace norm including the three adjoint colors. Thus
\[
\|H_U-H_{U'}\|_1\le12\sum_e d_e.
\]
Each real \(H\) has gap \(\gamma=1/\sqrt2\). Subtract the two sign-resolvent integrals and use the resolvent identity before integrating:
\[
\|\mathrm{sign}(H_U)-\mathrm{sign}(H_{U'})\|_1
 \le\frac1\pi\int_{\mathbb R}\frac{\|H_U-H_{U'}\|_1}{\gamma^2+t^2}\,dt
 =\gamma^{-1}\|H_U-H_{U'}\|_1 .
\]
The difference is absolutely integrable; each individual sign integral may equivalently be read as its symmetric limit. The factor \(1/2\) in the true donor \(D\) remains. In each actual \(Q\) cell, the row-block difference has rank at most 12 and norm at most \(\sum_{e\text{ in cell}}d_e\), by Cauchy–Schwarz with the 81 weights \(1/9\) and telescoping actual path products. An internal edge is used by at most one cell. Therefore the difference \(Q_U^TQ_U-Q_{U'}^TQ_{U'}\) has trace norm at most \(24\sum_e d_e\), using both coisometries. In all,
\[
\|L_U-L_{U'}\|_1 \le(6\sqrt2+24)\sum_e d_e <33\sum_e d_e.
\]

The skew matrices \(CL_U\) have positive Pfaffians with the original orientation: along \(L(t)=(1-t)L_U+tI\), accretivity remains strict, \(CL(t)\) remains skew, and \(\gamma_5\)-Hermiticity and strict right-half-plane eigenvalues give positive real determinant. At \(I\), \(\operatorname{Pf}C=1\). By the determinant product bound \(|\det(I+A)|\le e^{\|A\|_1}\), use the **two endpoints** \(L_{U'}^{-1}(L_U-L_{U'})\) and its reverse, not a path through gauge fields:
\[
 \exp[-(33/2c_*)\textstyle\sum d_e]\le
 {\operatorname{Pf}(CL_U)\over\operatorname{Pf}(CL_{U'})}
 \le\exp[(33/2c_*)\textstyle\sum d_e].
\]
Thus the price of releasing \(j\) locally controlled edges is local in \(j\) even across disconnected admissible sectors. Fundamental chord differences bound \(d_e\) by twice those chords. For an independent coordinate on a literal three-link product, include every changed solved edge in the sum; no assertion that a nonlocal flow preserves this local support is made.

## 2. Complete original block-source coefficient domination

At fixed \(U\), the literal Gaussian block with \(\chi\) and linear original rows \(F_i\lambda\) integrates \(\lambda\) into \(3^{-6V_c}\operatorname{Pf}(CL_U)\) times one skew Gaussian in all retained \(\chi\) and odd source generators. Its covariance includes both the direct \(3C\) term on \(\chi\) and the full term induced by \((CL_U)^{-1}\). For a subset \(J\) of \(2k\) coordinates, its coefficient is a complementary or bordered Pfaffian, equivalently the principal \(2k\)-Pfaffian of this induced skew coefficient matrix, with the original sign ordering.

More precisely, factor the combined skew matrix as \(R\operatorname{diag}(3C,(CL_U)^{-1})R^T\) with signs as fixed by normalized Gaussian integration, where a retained \(\chi\) row has direct unit norm and fine row of norm \(\sqrt3\) from the actual \(Q\) block; an original \(F_i\) row has only the fine factor of norm \(\|F_i\|\). A change of sign in the second diagonal block, if sources are ordered oppositely, does not affect the estimate. For the inherited \(c_*\le1/3\), its operator norm is at most \(c_*^{-1}\). Exterior Gram/Hadamard gives
\[
 |\operatorname{coeff}_J|
 \le3^{-6V_c}\operatorname{Pf}(CL_U)\ c_*^{-k}\,
      2^{\#(J\cap\chi)}\prod_{i\in J\cap\eta}\|F_i(U)\|.
\]
One proof is to normalize each row, factor the resulting matrix determinant through its \(2k\)-dimensional exterior Gram, and take its square root. This works through all physical zero-mode strata because only the actual lift is inverted. It retains original \(Q\) transports and all contacts in the exact polynomial; the inequality does not replace their signs. Gauge-dependent root-local row norms and spectators can be retained as pointwise factors, or bounded on the released patch. Finite polynomials sum termwise with their declared coefficient weights. For arbitrary scale-changing joint norms this coefficientwise bound is not a transport theorem for that norm.

## 3. One-shell tail on an honest released portion of the exact fiber

Starting with the actual fiber of the ordered three-link product, choose a set \(S\) of *free private edges*: none participates in any retained ordered product, and no two chosen edges occur in a common plaquette. Fix all remaining fine variables in that fiber. Haar disintegration is then exactly one normalized Haar coordinate per chosen edge. This is also valid in any additional exterior conditioning that leaves these same private coordinates unconstrained with those reference measures. A general gauge flow is not assumed to have that property.

At fixed exterior the six plaquette Wilson exponents meeting a chosen edge \(e\) yield \(a_e q\cdot q_e^*\), \(a_e=\beta|h_e|\), with quaternion \(q_e^*\) the true staple maximizer. Suppose \(|h_e|>0\), and there are explicit \(\delta_e>0\), \(w_{\min,e}>0\) so that in the full chord ball \(u_e=|q-q_e^*|\le\delta_e\) the six smooth factors lie in \([w_{\min,e},w_{\max}]\). For example this holds when the maximizer has an exterior angular slack into a fixed compact positive interior of all six corrected plaquette weights. The condition is local and directly verifiable from the six actual exterior staples. Let \(\delta_e\le1\), \(a_e\delta_e^2\ge1\); for low \(a_e\) one can instead use the unoptimized ball formula below.

At the product center write \(P_*=\operatorname{Pf}(CL_{q^*})>0\). By the endpoint lemma the actual first-lift vacuum weight divided by \(P_*\) sits between \(\exp(\mp K\sum_{e\in S}u_e)\), \(K=33/c_*\), on the admitted fiber; outside it the original coefficient is zero. Since \(q\cdot q_e^*=1-u_e^2/2\), the total unnormalized vacuum density relative to the center Wilson factors and \(P_*\) lies above the product of \(w_{\min,e}^6\exp[-a_e u_e^2/2-Ku_e]\) on product slack balls and below the product of \(w_{\max}^6\exp[-a_e u_e^2/2+Ku_e]\) on the actual support. No assertion of product physical law is made.

For one edge Haar measure has exact chord density \((2/\pi)u^2\sqrt{1-u^2/4}\,du\), \(0\le u\le2\). The lower ball of radius \(z_e=\min(\delta_e,a_e^{-1/2})\) contributes at least
\[
 w_{\min,e}^6 {z_e^3\over3\pi} e^{-a_e z_e^2/2-K z_e}.
\]
The numerator tail \(u_e\ge r_e\) is at most
\[
 C\,w_{\max}^6 a_e^{-3/2}
          \exp(K^2/a_e-a_e r_e^2/8)
\]
by \(Ku\le a_e u^2/4+K^2/a_e\) and the Haar density upper bound. With \(a_e\delta_e^2\ge1\), the powers of \(a_e\) cancel exactly; the sufficient per-edge ratio is
\[
p_e(r_e)=C(w_{\max}/w_{\min,e})^6
     \exp\{1/2+K/\sqrt{a_e}+K^2/a_e-a_e r_e^2/8\}.
\]
Thus the conditional probability in the actual normalized first-lift vacuum for every selected \(u_e\ge r_e\) is at most \(\min(1,\prod_{e\in S}p_e(r_e))\), locally with no \(e^{CV}\). The rooted marked numerator has the same product bound times the stated complete coefficient envelope after division by this same first-lift vacuum; it is not a probability normalized by its own potentially vanishing signed coefficient. For arbitrary collections of private releases obeying the exterior hypothesis, a bounded-degree plaquette-touching graph allows a separated subfamily of at least \(|S|/(\Delta+1)\) by greedy packing, providing the ingredient for a spatial animal estimate. A volume-independent product constant by itself does not imply scale accumulation: suffice only when \(\beta |h_e| r_e^2\) beats spatial entropy and source weights on the actual scale. The proof retains all admitted topological sectors; it does not require any field interpolation from numerator to denominator.

## 4. Fine absolute chart is impossible even conditional on typical true flowed exterior

Now examine the fine criterion in c6eeb14 (RG_NATIVE_FINE_CHART_PROBABILITY_OBSTRUCTION.md), not assuming its native Wilson pressure comparison. On \(N^4\), let \(G_N\) permit any gauge-dependent or gauge-selected envelope with \(\sup_a\sum b_{xj}(1+d(a,x))^{-3}\le\alpha_*\), \(b_{xj}\ge\|\operatorname{Ad}U_j^g(x)-1\|\). Its gauge-invariant necessary event and private-edge packing from that note use only elementary incidence: some orientation has \(V/2\) small plaquettes with adjoint chord \(O(N^{-1})\), and they contain at least \(\lceil V/6\rceil\) whose chosen private links touch no other selected event. Under **reference Haar alone** each selected cap costs \(O(N^{-3})\) after conditioning on all its other edges; the cap has at most two SU(2) center components. Union over choices gives \(\mathrm{Haar}(G_N)\le e^{C V}N^{-V/2}\) for all sufficiently large \(N\). The existence of a chart in *any* gauge has already been absorbed into this necessary event.

Divide all plaquette factors by the identical constant \(e^\beta\) (it cancels in every stated comparison) and let \(\mu_{\rm lift}\) be the actual normalized first-lift vacuum \(\operatorname{Pf}(CL)\prod W_\beta\,dU/Z\). For \(m\in[0,1]\), \(\|L\|\le2\), and the reduced Wilson part is at most one. The full positive smooth cutoff \(w\) is bounded; hence the integrand is bounded above by \(e^{CV}\) everywhere. A denominator lower bound uses a product Haar ball in the **actual** overlap support: all fundamental links within \(r_0/\sqrt\beta\) of identity for fixed sufficiently small \(r_0\) and \(\beta\ge1\). Each plaquette is within \(4r_0/\sqrt\beta\) of identity, where each \(w\) has a fixed positive lower bound. The reduced Wilson factor costs only \(e^{-CV}\), each link Haar ball costs \(c\,\beta^{-3/2}\), and C01 gives \(\operatorname{Pf}(CL)\ge c_*^{6V}\) everywhere in the ball. Therefore \(Z\ge e^{-CV}\beta^{-6V}\) with no \(m\downarrow0\) loss. The same proof applies to an explicitly supported closed center \(B\) if one fixes a smooth torus-flux lift with corrected plaquette defects \(O(N^{-2})\) (see separate A09 packet), and retains that \(B\) consistently in all plaquette factors. At \(B=0\) already all internally allowed topological components are present in the upper numerator.

At the first physical stiffness \(\beta=4\log N\), the resulting native **adjoint-overlap** bound is
\[
 \mu_{\rm lift}(G_N)\le
 \exp[-\tfrac12 V\log N+6 V\log\beta+CV].
\]
A fixed-degree or full coordinate-source envelope from Section 2 multiplies this only by its explicit degree and row norms; for \(O(V)\) uniformly bounded rows with an exponentially bounded total coefficient weight, the exponent only changes by \(O(V)\). No source-free action estimate is substituted for that Pfaffian control.

In particular let \(Y=\Phi(U)\) be *any* measurable actual coarse or flowed exterior and give \(Y\) its **exact** \(\mu_{\rm lift}\)-pushforward law. If \(\mu_{\rm lift}(G_N)\le\varepsilon_N\), then
\[
 (\Phi_*\mu_{\rm lift})\bigl\{Y:
      \mu_{\rm lift}(G_N\mid Y)>\sqrt{\varepsilon_N}\bigr\}
     \le \sqrt{\varepsilon_N}
\]
by exact disintegration and Markov. The fine chart cannot be made typical by conditioning on typical flowed exteriors, even if one chooses a chart using the actual exterior and all gauge freedom. This is an obstruction to calling the event “small field” if it still tests absolute native fine links with that envelope. It is not a claim about the smallness of a genuinely flowed field or a new, centered coarse norm.

## 5. Exact missing C12 supplier

Sections 1–3 give one genuine conditional free-fiber shell estimate with *local* Pfaffian and complete rooted coefficient prices on explicitly slack staple exteriors. Section 4 is a rigorous obstruction on the whole normalized overlap support, including the pushforward exterior. The needed step is a compatible genuinely flowed/covariantly centered **cutoff event whose actual pushforward exteriors admit the requisite local surgery or otherwise supply the same conditional coercivity**, with the weight and sourced correction jointly estimated across scales. Total conditional gauge admissibility alone does not give the needed slack, and arbitrary flow is not shown to preserve private-link reference coordinates. C11 dependencies, complete all-scale C12, and score remain open.

## 6. An actual admitted exterior has arbitrarily pinched conditional support

This is a finite counterexample to a uniform slack/Haar anti-concentration assumption on all original fibers. The exact normalized geodesic support radius of \(w=f*f\) is \(R=4\arcsin(1/480)\): triangle inequality gives necessity, and the geodesic midpoint makes both factors strictly positive on a Haar-open set when the distance is less than \(R\). Work on a periodic lattice of each period at least six and compatible with the first block. Take links in one direction \(i\) depending only on \(x_j\) for \(j\ne i\), all other links trivial. Set them to \(c_\pm=\exp[\pm i(R-\eta)\sigma_3]\) on the layers \(x_j=\pm1\), respectively, and to identity on every other layer. These layers are not adjacent. The only nontrivial plaquettes are \(ij\), their angles have magnitude \(R-\eta<R\), and the full actual field has strictly positive smooth overlap gauge weight. Keep the AP seam unchanged. Release one \(i\)-link at \(x_j=0\) at a transverse site away from all retained straight coarse paths; the fixed exterior is realizable under the true Haar fiber and remains inside the support for a nonempty open range of this link.

The two \(ij\) plaquettes meeting that link force \(\operatorname{dist}(q,c_\pm)<R\). In quaternion coordinates write \(q_0\) for the scalar coordinate. Adding the two cosine inequalities gives \(q_0\cos(R-\eta)>\cos R\), hence
\[
 |q-1|^2<2\bigl[1-\cos R/\cos(R-\eta)\bigr]\le 2\eta\tan R.
\]
The true first-lift vacuum and all source measures are therefore supported inside a shrinking cap as \(\eta\downarrow0\), even though the original field remains strictly admitted for every positive \(\eta\). In particular no volume-uniform Haar density bound independent of exterior slack or fixed-radius conditional reference ball can hold uniformly on all positive exterior fibers. For each positive \(\eta\), a sufficiently small open perturbation of the frozen variables preserves strict feasibility and the cap estimate with an enlarged constant, so the obstruction is not confined to a measure-zero exact Cartan exterior. This does not disprove useful tails centered using the actual constrained fiber (the small support helps some such tails). It shows why the uniform exterior hypothesis of Section 3 must be proved from a genuine good flowed exterior or replaced by a comparison that measures its actual feasible geometry.

