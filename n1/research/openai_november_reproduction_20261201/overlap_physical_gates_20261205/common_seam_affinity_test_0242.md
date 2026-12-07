# A conditional common-seam test for removing the pinned-collar entropy

The fixed-width rough patches have useful exact-clock source control but only \(\exp[-cV\log N]\) weight in the original massless vacuum units, even after gauge saturation. A remedy must not require two independent samples to have the same fine link values. The following test divides the comparison into the native quantities that must actually be bounded; it does not supply their bounds.

## Disintegrate once and keep the common gauge density once

Use original link Haar coordinates \((z,x,y)\), where \(z\) is a chosen common boundary collar and \(x,y\) are the remaining coordinates in the two halves. Haar disintegration includes the fixed tree normalization if a shared gauge frame is chosen. Let \(\lambda(dz)\) be the common reference measure on collar coordinates. Use \(F_{\rm ch}(z)\) for a restricted integral of the **original two exact-clock source** conditional on \(z\), divided only by the reference collar density if needed so its unconditioned integral is \(\int F_{\rm ch}\,d\lambda\). Let \(F_1,F_2\) be the corresponding *single-copy* neutral integrals in the two physical sewn geometries against that same base measure. Each of these densities includes the original collar Wilson factor and smooth weight once, in addition to the appropriate remaining gauge factors and Pfaffian. Thus a geometric mean contains the common gauge factor exactly once. No massless vacuum density has been reassigned to a charged field.

If a conditional swap proof on a measurable accepted collar set \(A\) yields \(F_{\rm ch}(z)\ge c\sqrt{F_1(z)F_2(z)}\) with a uniform constant, put \(M_i=\int_A F_i\,d\lambda>0\) and let \(\nu_i\) be the normalized collar law on \(A\) with density \(F_i/M_i\). Then
\[
 \frac{\int F_{\rm ch}\,d\lambda}{Z_0}
 \ \ge\ c\frac{\sqrt{M_1 M_2}}{Z_0}\,
       \int_A\sqrt{d\nu_1\,d\nu_2}.
\]
A matching upper holds for the restricted contribution if the pointwise conditional comparison is two-sided. Sharing \(z\) in the conditional calculation incurs no collision probability; treating \(z\) as two independent draws and conditioning on equality would be a different law. This leaves three logically distinct requirements: the conditional overlap/source exchange with the true AP signs and terminal masses; accepted neutral masses \(M_i\) in original vacuum units; and the overlap of their **actual normalized collar laws**.

## Interpolation test and its exact scale

When the two accepted densities are positive on their common set and have finite tilted log moments, set
\[
 h=\log(F_2/F_1),\quad
 L(u)=\log\mathbb E_{\nu_1}e^{u h},\quad
 d\nu_u=e^{u h-L(u)}d\nu_1.
\]
If support is not common, first restrict both masses to an actual common set and charge the excluded mass; the following does not apply by setting an infinite \(h\). At finite cutoff with the stated integrability \(L''(u)=\operatorname{Var}_{\nu_u}h\) on \(0<u<1\). Applying the exact midpoint interpolation formula yields
\[
 -\log\int_A\sqrt{d\nu_1\,d\nu_2}
 =\int_0^1 \frac12\min(u,1-u)\,
             \operatorname{Var}_{\nu_u}(h)\,du.
\]
For bounded \(h\) this follows directly by two integrations by parts: the triangular weight vanishes at the endpoints, has derivative \(+1/2\) on \((0,1/2)\), and derivative \(-1/2\) on \((1/2,1)\). More generally it follows on compact subintervals and by endpoint limits whenever the log moments and weighted variance integral exist. In particular a uniform upper bound \(C\) on the tilted variance costs at most \(C/8\) in the log affinity; a harmless extensive value common to all \(z\) cancels, whereas \(O(N^3)\) varying seam noise does not. Alternatively, a bound of order one on \(D(\nu_1\|\nu_2)\) costs at most half that value in the log affinity by Jensen, when the entropy is finite.

The next nontrivial estimate is therefore on fluctuations of the log ratio of the *two sewn neutral conditional partitions*, not bulk pressure or a sup displacement over all seam links. The independent-seam holonomy calculation gives a restricted example of why an order-one trace-norm comparison can survive \(O(N^3)\) native variables when only nonlocal winding modes distinguish the histories. It does not prove that the two actual charge-four sewing partners differ only by such modes, does not bound their accepted neutral masses, and does not score.
