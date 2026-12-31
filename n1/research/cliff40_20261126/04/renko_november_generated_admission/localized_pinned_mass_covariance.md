# Connected mass covariances up to distance proportional to β, on every eligible torus

Issue #138, cliff40-04, Wilson–Majorana C15, PR #274, input **c314346715d8feaee109cced66676fe5bbecacf8**. Issue owner Renko6626. Written calculation by OpenAI Codex. Use the first bare elementary \(L=3\) step, \(W=0,\ V=I\), the original branch receipt and its two fixed positive cutoffs, the real penalty \(p>0\), intrablock forest, signed mass \(|m|\le1/108\), all fine spin and colour components, and the antiperiodic spin seam. Keep the original thermal arithmetic and patch collars. Distances below are the coarse periodic nearest-neighbour distances. The proof boxes may wrap.

For \(R_n=\eta\sum_{j=0}^n(I-\eta M)^j,\ \eta=\gamma/100,\ R_\infty=M^{-1}\), let \(F_{y,n}=\operatorname{Tr}(P_y R_n)/2\). Fix any \(0<s\le s_0\) from [the pinned-chart proof, (7)–(9)](pinned_chart_mass_covariance.md). Let \(h\) be its cube half-width, \(t_h=4\sin^2(h/2)\), and take \(b_*=t_h/(2K_1)>0\) and \(\beta t_h\ge2K_0\) from [the joint-alarm proof, (7), (9)](posterior_mass_alarm_shell.md). At the same stage there are constants \(C_s,\beta_s<\infty\) such that, on **every eligible torus** and for all \(n,n'\in\mathbb N\cup\{\infty\}\),
\[
 r=d(X_y,X_z)\le b_*\beta/(2s),\quad \beta\ge\beta_s
 \quad\Longrightarrow\quad
 |\operatorname{Cov}_{\nu_I}(F_{y,n},F_{z,n'})|
       \le C_s\beta^{-2}e^{-sr}.                                      \tag{1}
\]
The entire torus may be arbitrarily larger than the pair separation and the auxiliary balls below. This covers the two specified separated mass polynomials with \(n=n'=\max(0,\lfloor d_\infty(X_y,X_z)/4\rfloor-1)\) from the native max-distance read rule. Inequality (1) retains \(r=d_1(X_y,X_z)\). It also covers the original unsmeared mass Hessian covariance. The statement is for the intermediate physical posterior at its original zero-shift denominator.

## Local conditional law

For an integer \(a\ge1\), take \(\Omega=B_d(X_y,r+a)\) and \(\Omega^+=B_d(X_y,r+a+2r_0)\) on the torus. Increase \(r_0\), if necessary, to the integer diameter of every original finite stencil determining each \(S_x\), including its whole guarded predictor, both endpoint tag samplers and their frame patches. This is the same finite stage geometry as §2 of the joint-alarm proof. A larger \(r_0\) may be used throughout (including when defining \(s_0\) in (7)). Both tested roots are at distance at least \(a\) from every cell outside \(\Omega\). If \(\Omega\) is the whole torus, all exterior comparisons below have zero cost.

Use the exact auxiliary uniform implementation of the site/bond likelihood. Fix all the uniforms \(u\), and the exterior free links \(v\) with origins outside \(\Omega\). Let \(G\) mean all free links in \(\Omega^+\) have their three principal exponential coordinates in \((-h,h)\). Conditional on \(G,u,v\), the interior free coordinates \(x\) have Lebesgue density on their product cube proportional to
\[
 e^{-\Phi_v(x)},\quad
 \Phi_v(x)=\beta\sum_{\ell:\ I_\ell\cap\Omega\ne\varnothing}s_\ell(x,v)
             -\log f_m(x,v)-\sum_{e\in\Omega}\log J(x_e).               \tag{2}
\]
Here \(I_\ell\) is the fixed complete stencil of an original face or pin, measured by cell of link origin. Each retained stencil lies in \(\Omega^+\), so the actual strict frame/predictor branches give a common analytic \(s_\ell\) for every uniform and tag on the cube. Stencils disjoint from the interior are constants at fixed exterior and fixed uniforms. They cancel *before* differentiating (2). The Pfaffian is the **entire original oriented positive bare multiplier**, and its full \(v\) dependence remains. The Haar Jacobian \(J\) is the one in the pinned-chart proof. All conditioned denominators are strictly positive finite integrals over this cube. Integrating these normalized laws against the true conditional exterior/uniform marginal recovers the original law restricted to \(G\). The signed terminal physical denominator is outside this intermediate step. Almost-everywhere choices on coordinate-cut boundaries do not affect the integral.

For \(i,j\) inside \(\Omega\), the Hessian of the first term in (2) is the corresponding principal submatrix of the all-good gauge Hessian multiplied by \(\beta\). To see this, take the comparison field identical on \(\Omega^+\) and equal to identity elsewhere. Locality of each retained stencil gives **equality** of these derivatives. This comparison is used only for the gauge term. On the actual full field \((x,v)\), the compact inverse bound (5) of the pinned-chart proof and its trace formula (6) bound both the Pfaffian Hessian and its exponentially conjugated row/column sums, even if some distant links are rough. The scalar Jacobian remains one-link local. Thus the same conjugated lower bound \(\beta g/2\) holds for the Hessian of (2) on the interior cube. The reflected rectangle proof of (8), with just its interior variables, gives for every such exterior
\[
 |\operatorname{Cov}_v(A,B)|\le {2\over\beta g}
       \|W\nabla_\Omega A\|_{L^2(v)}
       \|W^{-1}\nabla_\Omega B\|_{L^2(v)},\qquad
 W_i=e^{s d(c_i,Y)},\quad Y=\{X_y,X_z\}.                              \tag{3}
\]
All ensemble changes in (2) and (3) are conditional probability identities inside the original model.

## Comparing three normalized moments

Consider \(A=F_{y,n}, F_{z,n'}\), or \(F_{y,n}F_{z,n'}\) in the same original full configuration. On compact fields \(|F_{y,n}|\le12/\gamma\), uniformly in degree. The one-insertion estimate in (9) of the pinned-chart proof gives \(\sup\|W\nabla_\Omega A\|_2\le C_1\) for all three choices. The product follows from the product rule and both uniform suprema. There is also the bound \(|D_jA|\le C_2 e^{-s d(c_j,Y)}\) for an exterior link \(j\) differentiated along a unit-speed left group direction. In either case the calculation inserts one bounded derivative \(M_j\) in the true ordered polynomial between two compact \(T\)-powers. The same proof applies to exponential coordinates in the good collar, with a uniform speed factor on its closed cube. These bounds use the geometry and summable majorants of (9), including \(s_0\le\alpha/2 < b=\log(1+\gamma/32)\). The derivative of any one link outside the chart is taken as a group tangent, hence requires no logarithm of its current value. The finite stencils for \(M_j\) are smooth everywhere on the compact gauge group.

Move a single exterior link \(j\) with all other links fixed. Inside \(\Omega^+\setminus\Omega\), take the straight segment in its three exponential coordinates to zero. Beyond \(\Omega^+\), take a compact group geodesic to identity. Each path has a uniformly bounded parameter length and speed, or may be reparametrized with total length bounded by a fixed stage constant. The collar remains good throughout. For the normalized expectation with density (2),
\[
 D_j E_v A=E_v D_jA-\operatorname{Cov}_v(A,D_j\Phi_v).               \tag{4}
\]
There is no derivative of a hard exterior-only tag or action factor in this equality. Compactness at finite volume, the fixed interior cube and positivity justify differentiating under its integral for each link path. An additive \(x\)-independent term in the score drops out of the covariance.

For an interior real coordinate \(i\), the matrix of mixed derivatives \(\partial_iD_j\Phi_v\) has a uniform bound of the form
\[
 |\partial_iD_j\Phi_v|\le
       \beta H\,{\bf1}_{d(c_i,c_j)\le r_0}
       +H'\bigl({\bf1}_{d(c_i,c_j)\le2}
                   +e^{-2\alpha [d(c_i,c_j)-2]_+}\bigr).              \tag{5}
\]
The constants absorb a uniform unit-tangent conversion on the good cube. A gauge term with such a mixed derivative reads only good links in its full stencil, so its derivative costs the finite local second-derivative bound. When \(j\) is beyond the collar this term is absent. The two Pfaffian terms come from \(\tfrac12\operatorname{Tr}(R M_{ij}-R M_j R M_i)\) with the exterior physical link tangent and the interior chart derivative. Their finite-rank stencils and two compact inverse legs give exactly the indicated envelope for any values of the distant links. No Haar Jacobian mixes an interior and exterior coordinate. The constants may be specified by the finite-stencil suprema over the good cube for the gauge term and over compact links and unit tangents for the Wilson–Majorana terms, as in (5)–(7) of the pinned-chart proof.

The triangle inequality gives \(W_i^{-1}\le e^{-s d(c_j,Y)} e^{s d(c_i,c_j)}\). Summing the square of (5) with this weight over \(i\), at fixed \(j\), gives \(\|W^{-1}\nabla_\Omega D_j\Phi_v\|_2\le C_3(\beta+1)e^{-s d(c_j,Y)}\). A ball of radius \(r_0\) and a convergent integer-lattice exponential sum, with at most \(12L^4\) interior coordinates per cell, bound this constant on all tori. Inserting this estimate and the preceding \(C_1,C_2\) in (3) and (4) gives
\[
 |D_j E_v A|\le C_4 e^{-s d(c_j,Y)},\qquad
 C_4=C_2+4C_1C_3/g,\quad \beta\ge1.                                 \tag{6}
\]
Now replace all exterior links by identity one at a time. Every intermediate exterior preserves the good collar and (6) is uniform in their order, in the unused uniforms, and in all masses and polynomial degrees. Since \(d(c_j,Y)\ge a\) there and \(e^{-t d(j,Y)}\le\sum_{w\in Y}e^{-t d(j,w)}\), the sum over exterior links costs at most \(C_5 e^{-sa/2}\). Explicitly \(C_5=8L^4 \ell_* C_4[(1+e^{-s/2})/(1-e^{-s/2})]^4\) suffices with \(\ell_*\) the larger of the uniform good-collar and compact path lengths in the units of (6). This gives
\[
 |E_v A-E_{\bf1} A|\le C_5 e^{-sa/2}.                                \tag{7}
\]
The identity-exterior law in (7) is the same for all three moments and is independent of all tag uniforms. A common \(\pi\) colour rotation about a coordinate axis preserves its interior cube and its fixed identity exterior. Thus the two zero-mean gradient estimates in the pinned-chart proof (9) apply on this restricted cube, using interior derivatives only and their full-field majorants. Consequently its covariance of the two original \(F\)'s is at most \(4K_2^2 e^{-sr}/(\beta^2g^2)\).

## Returning to the whole posterior

Average (7) over the true \((u,v)\) marginal **conditional on \(G\)**. Integrating the three moment comparisons first and then forming their covariance bounds the difference between the covariance on \(G\) and the identity-exterior covariance by \((1+24/\gamma)C_5 e^{-sa/2}\). Both first moments in the product may change. Passing from \(G\) to the full measure costs at most \(6(12/\gamma)^2 \nu_I(G^c)\), by the same probability-mixture identity as in the pinned-chart proof. Each failure implies \(X_x\ge t_h\) for a cell in \(\Omega^+\). The original joint-alarm estimate and a union bound give
\[
 \nu_I(G^c)\le [\,2(r+a+2r_0)+1\,]^4 e^{-b_*\beta}.                  \tag{8}
\]
Only this auxiliary region enters (8), even when a much larger torus has failures elsewhere.

Take \(a=\lceil 2r+(4/s)\log\beta\rceil+1\). Then \(e^{-sa/2}\le\beta^{-2}e^{-sr}\). For \(r\le b_*\beta/(2s)\), the fourth-degree prefactor in (8) is at most \(C_{s,b_*,r_0}(1+\beta)^4\). The function \(\beta^2(1+\beta)^4e^{-b_*\beta/2}\) has finite supremum on \([1,\infty)\). This proves (1), with all constants depending only on the stated stage and \(s\). For the original cover/diameter price \(\lambda=\kappa/B+\mu<s\), the source hull rooted anywhere and restricted to these pairs is therefore at most
\[
 \tau_*^2 L^8 e^{2\kappa}
 \left({1+e^{-(s-\lambda)/2}\over1-e^{-(s-\lambda)/2}}\right)^8
 C_s/\beta^2.
\]
Indeed each chosen shortest path meeting the anchor \(o\) satisfies \(d(X_y,o)\le r\). Keeping half the spare exponent for this root move and half for the endpoint sum yields the displayed price. Coincident sources retain their physical Taylor factorial. This conclusion applies to arbitrarily large volumes at every admitted \(\beta\) for the displayed separation window. The current error term (8) gives no decay as \(r\to\infty\) at fixed \(\beta\), so arbitrarily distant partners on arbitrarily large tori, higher physical cumulants, and later C15 admission remain open.

**Sources.** The tagged predictor, finite likelihood and noise are [October Block.lean L33–72](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Block.lean#L33-L72). Strict frame and predictor branches and their continuity are [Patch.lean L102–184](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Patch.lean#L102-L184) and [Measurable.lean L50–73](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Measurable.lean#L50-L73). The original physical mass and contact formulas are [PR #274 input, weighted_root_hull_note.md (14)–(22)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/c314346715d8feaee109cced66676fe5bbecacf8/n1/research/cliff40_20261126/04/renko_november_generated_admission/weighted_root_hull_note.md#L146-L226). The companion proofs derive the curvature, positive Pfaffian, alarm and gradient bounds used here. The normalizer in (4) is the actual conditional scalar one. The expectation compared to the identity exterior in (7) is an auxiliary ratio and is removed in the final physical answer.

## Exact finite controls

The following standalone block checks the two-mark boundary distance on wrapping two-dimensional tori, the weight used for the exterior sum, and the sign and normalization of (4) on rational probability fixtures. The compact gauge integrals are treated in the written proof above.

~~~python
from fractions import Fraction as Q
from itertools import product

geometry = weighted = normalized = 0
for side in (3, 5, 7, 9):
    cells = list(product(range(side), repeat=2))
    def d(x, y):
        return sum(min(abs(i-j), side-abs(i-j)) for i, j in zip(x, y))
    y = (0, 0)
    for z in cells:
        r = d(y, z)
        for a in (1, 2, 3):
            geometry += 1
            for j in cells:
                if d(j, y) <= r + a:
                    continue
                dj = min(d(j, y), d(j, z))
                assert dj >= a
                q = Q(2, 3)
                assert q**(2*dj) <= q**a * (q**d(j,y) + q**d(j,z))
                weighted += 1
for k in range(1, 38):
    w = [2, 3+k, 5, 1+2*k]
    A = [3, k-4, -5, 2*k-1]
    DA = [k, 8, 1-k, -2]
    H = [-3, 3*k-1, 2, 9-k]
    Z = sum(w)
    N = sum(a*b for a,b in zip(w,A))
    DN = sum(wi*(di-ai*hi) for wi,di,ai,hi in zip(w,DA,A,H))
    DZ = -sum(wi*hi for wi,hi in zip(w,H))
    EDA = Q(sum(wi*di for wi,di in zip(w,DA)), Z)
    EAH = Q(sum(wi*ai*hi for wi,ai,hi in zip(w,A,H)), Z)
    EH = -Q(DZ, Z)
    assert Q(DN*Z-N*DZ, Z*Z) == EDA - (EAH-Q(N,Z)*EH)
    normalized += 1
print(geometry, weighted, normalized)
~~~

**Verification.** Executing the complete Python block using Python 3 with isolated mode and bytecode writes disabled returned exit 0 with counts `492 4760 37` for pair/radius cases, exterior-cell inequalities and normalized derivative identities. A separate OpenAI Codex agent reviewed the conditional normalization, complete good collars, compact Pfaffian derivatives, comparison to a common identity exterior, and the distance bound (1). This is an internal AI written-proof review. The localization theorem has a human-readable proof above and has no accompanying Lean formalization.
