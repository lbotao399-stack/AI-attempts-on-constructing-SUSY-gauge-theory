# U09 | One-link deletion averages and isolated quartet flow

The result is a finite-cutoff estimate on the original four-AP overlap configuration space. **A closed strip costs its exact width times a one-sided derivative integral, plus an explicit local mass at small slope.** There is no assumption that the height has a BV density. A separate finite-volume example explains why that assumption would lose actual configurations.

[The analytic construction](SINGLE-LINK.md) proves a one-link fold on an open family and a volume-scale obstruction to uniform single-link sublevel constants. See the [punctured neighborhood argument](../Quartet/README.md), the [zero atom](ATOM.md) and the [source register](SOURCES.tsv).

## 1. Original measure, projection and derivative

Use normalized product Haar $dH$, the original gauge density $g_\beta$ including every collar, half overlap $D$, and the real part $Z_0>0$ of the original massless denominator. Fix a positive link $e$. Write $X$ for the velocity of left translation of that link by $\operatorname{diag}(e^{it},e^{-it})$. Hold every other link fixed. For a localized, even complete-quartet chart choose a rank-four spectral projection $P$ of $D^*D$ for the unique quartet below a squared threshold $d\le1$. Write
$$
 v=\tfrac14\operatorname{Re}\operatorname{tr}(P D^*D)=c^2,
 \quad W=\chi g_\beta\prod_{i\ne 1}v_i/Z_0,
 \quad M=(1-v)W,
 \quad vW=\chi g_\beta\operatorname{Re}\operatorname{Pf}(CD)/Z_0.
$$
Here $v_i=c_i^2$. The tag is local. The cutoff $\chi\ge0$ includes the actual retained likelihood when applicable. The identities keep the same spectator product and vacuum divisor at zero. The final equality uses the pinned mass-polynomial factorization on this chart. The one-mark coefficient here is a positive scalar weight. The sign and contact rules of the full opposite-Weyl observable remain separate.

For $B=XD$, the squared-height velocity is
$$
 S=Xv=\tfrac14\operatorname{Re}\operatorname{tr}\big(P(B^*D+D^*B)\big).
$$
Differentiation of $P^2=P$ gives $P(XP)P=0$. Since $P$ commutes with $D^*D$, cyclicity kills the projection derivative in the trace. This holds through internal degeneracy. At a kernel quartet $S=0$. For a larger isolated cluster the unnormalized trace formula still holds, but its mean need not label any single height.

Use a smooth cutoff supported inside the chart. At a fixed regulator the Wilson gap makes the polarity analytic there. A Riesz contour separates the cluster, and the product on the complementary subspace is the positive fourth root of the determinant of $D^*D$ there. Hence no spectator frames need to vary smoothly. A larger smooth cutoff equal to one near the support gives a globally nonnegative extension of $v$ by zero. Extend $W$ by zero as well. The Lean hypotheses require continuous directional data for $W,XW,v,S,XS$ and the stated algebraic identities on active points. In particular the code does not prove the global spectral factorization or construct a chart partition from arbitrary raw histories. Hard isolation boundaries require either separate segments or a localization loss.

## 2. The estimate

For $r>0$, define $A=M S/(S^2+r)$ and $E=\{a\le v\le b\}$, $a\le b$. [quartet_marked_strip](../XuGap/Sprint25MarkedStrip.lean) proves
$$
 \boxed{\displaystyle
 \int_E M\,dH\ \le\ \int_E M\frac{r}{S^2+r}\,dH
   +(b-a)\int (-XA)_+\,dH.}
$$
The same estimate for $W$ follows from `regularized_strip`. It includes both endpoint ties. In particular the transported part gives zero mass to every singleton. The unrecovered term retains **all** original mass on $S=0$. The one-sided cost is explicit since
$$
 XA=(XM)\frac{S}{S^2+r}
       +M(XS)\frac{r-S^2}{(S^2+r)^2}.
$$
Here $XM$ includes the derivative of the cutoff and any retained weight. One cannot silently omit a boundary jump. On $S^2\ge r$, at least half the marked mass is transported, so that portion of the strip costs at most $2(b-a)\int(-XA)_+dH$. For any finite union of closed strips of total width $L$ the same estimate holds with the residual integrated once on the union and the derivative charged with factor $L$. Indeed one bounds the nonnegative transported density on the union by the sum of its strip integrals. A strip in the original height $c\in[\ell,h]$ uses $a=\ell^2$, $b=h^2$ for $0\le\ell\le h$. This is a change of variable on the **same** event.

**Proof.** Majorize $\mathbf1_{[a,b]}$ by a continuous trapezoid $k_\varepsilon\in[0,1]$ supported on $[a-\varepsilon,b+\varepsilon]$. For $x\ge0$ its primitive $p(x)=\int_0^x k_\varepsilon$ lies between zero and $b-a+2\varepsilon$. The integral of $X(p(v)A)$ vanishes by Haar invariance and differentiation under the integral on the compact space. Thus
$$
 \int_E SA\,dH\le\int k_\varepsilon(v)SA\,dH
 =-\int p(v)XA\,dH
 \le (b-a+2\varepsilon)\int(-XA)_+\,dH.
$$
Send $\varepsilon$ to zero on the scalar bound and use $M-SA=Mr/(S^2+r)$. This avoids assuming that no atom lies on a strip edge.

[segment_strip and orbit_strip](../XuGap/Sprint25Orbit.lean) also prove the transported estimate on a single real interval at fixed transverse data. For a cut segment $[u,w]$ add $(A(w))_++(-A(u))_+$ to the cost before multiplying by the width. This charge cancels when the endpoint values of $v,A$ agree. On the circle, divide both sides by $2\pi$. [cartan_average](../XuGap/Sprint25Cartan.lean) proves for every bounded measurable $F$ that
$$
 \int dH(U)\int_0^{2\pi}F(\Phi_tU)\,dt=2\pi\int F(U)\,dH(U).
$$
Thus the orbit calculation gives precisely the original measure after averaging. A normalized conditional probability on a fiber divides the whole inequality by its positive fiber mass. Zero-mass fibers contribute zero before normalization.

**Buffer version.** For continuous $k,j$ with $j\ge0$, $p'(x)=(1-x)k(x)-xj(x)$, put $A_W=WS/(S^2+r)$. [quartet_link_bound](../XuGap/Sprint25Quartet.lean) proves
$$
 \int k(v)M\,dH\le\int j(v)vW\,dH+
 \int k(v)M\frac{r}{S^2+r}\,dH+
 \int(-p(v)XA_W)_+\,dH .
$$
It applies the same identity to $A_W$ and drops the favorable untransported vacuum term. Both main terms are on the same configuration, with the original denominator. The closed-strip theorem needs no buffer.

## 3. Scope and remaining estimates

The [single-link construction](SINGLE-LINK.md) uses the actual four spin seams and a period-four helical perturbation. The analytic proof isolates one quartet before applying the implicit function theorem. In particular a regularity assumption excluding folds would remove a positive-measure family at fixed cutoff. The volume example keeps $c_1\asymp R/N^4$ over a whole link ball of radius $R$ while separating $c_2$. It rules out a uniform per-ball premise even though the total mass of such balls may be tiny.

For a family of charts with nonnegative cutoffs summing to at most one on the isolated event, sum the previous inequality and add the one-mark mass omitted by those cutoffs. Thus for the candidate boundary-strip gate the contribution to be estimated is bounded by
$$
 q_N^2\left(\text{uncovered marked mass}
  +\sum_i\int_{E_i}M_i\frac{r_i}{S_i^2+r_i}\,dH
  +\sum_i L_i\int(-X_i A_i)_+\,dH\right).
$$
Here $i$ enumerates chart pieces, $L_i$ is the sum of the squared-height strip widths, and all terms use the same divisor. The crowded contribution is separate. This formula only concerns the scalar one-mark part of that proposal.

The remaining work is to bound the derivative cost and small-slope mass **jointly at the selected scales**, pay uncovered/crowded charts and retained likelihoods, then propagate the original source factors, tests and contacts. No all-family estimate follows here. In particular the pinned physical window note gives a surviving signed low pair under its analytic assumptions. Nothing in this estimate asserts absolute disappearance of that pair. U09 remains at its frozen status.

## 4. Formal coverage

Nine Lean modules, 37 named theorem reports. The minimal imports for the original closed marked strip are LinkHaar, DeletionFlux, Quartet, ClosedStrip and MarkedStrip, all prefixed `Sprint25`. Orbit and Cartan give the conditional flow and exact circle normalization. ClusterSlope differentiates the literal projection trace, including the kernel case. Helix checks the central two-by-two determinant and squared Hilbert–Schmidt norm and the derivative $3(1+i)/2$ of the scalar polar defect formula. The Fourier reduction, polar identification, splitting, fold persistence, inverse-column and Schur estimates and smooth-field atom are analytic arguments. The Lean code does not claim these as machine-checked results.
