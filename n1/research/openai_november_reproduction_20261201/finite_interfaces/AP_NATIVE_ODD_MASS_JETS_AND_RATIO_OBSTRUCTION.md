# Native odd mass jets on the strict angular strip, and the sharp limitation for ratios

Keep the original Wilson–Majorana AP spin structure, \(V=N^4\), \(\beta=4\log N\), at a real mass \(m=O(\beta^{-1})\) in any fixed strict all-period angular strip already covered by all_period_clipped_normalization.md. Write \(a\asymp\beta^{-1}\) for its clipped singular-pair floor, \(p\) for the oriented physical Pfaffian and \(Z=Z(m)>0\). The good event and clipping weight here are those of the real base mass \(m\). In particular on good configurations \(p>0\), \(H_a=p\) and \(\Re D_m\succeq c(W+\beta^{-1})\). The original bad weighted error is \(\int_{\rm bad} e^{-\beta E_{\rm W}}H_a/Z\le C e^{-c'\beta^2}\), while the integrated good weight is \(1+O(e^{-c'\beta^2})\).

Use two original coherent source expansions with fixed maximum total degree \(2k\), odd in each of two time supports at periodic separation \(d\). Take bounded-norm canonical Grassmann rows and uniformly bounded sums of absolute coefficients. The rows and gauge spectators may be arbitrary on their indicated supports, and may be independent of \(m\), or admit a uniformly bounded holomorphic extension as the same physical prescription on the disks below. This last condition is needed for any \(m\)-dependent source conversion; simply bounding the real source norm without controlling its \(m\)-dependence would not suffice.

## Original normalized signed complex disk

For a complex uniform shift \(z\), the on-site mass skew form \(zC\) has \(6V\) unit Takagi pairs (in the original charge normalization). Expanding exactly in these pairs, a fixed \(2j\)-row undivided source cofactor at \(m+z\) is a sum of base-mass coefficients with \(2(j+l)\) rows, one term per chosen subset of \(l\) mass pairs. Each coefficient is dominated by \(a^{-(j+l)}H_a\) by original all-degree comass, including zeros; the exterior volume of normalized rows is at most one. The same holds for complex analytically extended normalized row families after a harmless fixed coefficient factor. Thus the bad numerator at \(m+z\) is bounded by
\[
 C a^{-j}(1+|z|/a)^{6V}\int_{\rm bad} e^{-\beta E_{\rm W}}H_a.
\]
For the unmarked partition *difference* use the same bound for nonempty subsets, so the bracket is \((1+|z|/a)^{6V}-1\).

On the good event complex shifts \(|z|\le c_0/V\) preserve \(\Re D_{m+z}\succeq c_1(W+\beta^{-1})\). Uniform good-site Green bounds follow from the scalar 4d covariant heat domination, or the good-site Sobolev argument in RG_NATIVE_TILTED_EXTERIOR_ONSITE_COVARIANCE.md. In detail with \(B_0=c_1(W+\beta^{-1})\), \(B_0^{1/2}D_{m+z}^{-1}B_0^{1/2}\) is a contraction by its accretive inverse; hence \(|\langle e_x,D_{m+z}^{-1}e_x\rangle|\le\langle e_x,B_0^{-1}e_x\rangle\le C\). Therefore \(|\operatorname{Tr}D_{m+z}^{-1}|\le CV\), uniformly along the disk. Integrate the exact \(\partial_z\log p=\tfrac12\operatorname{Tr}D_{m+z}^{-1}\), valid here by invertibility and oriented at the real base. This gives \(|p(m+z)/p(m)-1|\le e^{C V|z|}-1\). On the bad set the factor from the polynomial expansion is at most \(e^{C\beta}\), absorbed by \(e^{-c'\beta^2}\). Taking \(c_0\) small and using the anchored real good partition fraction proves \(|Z(m+z)-Z(m)|< Z(m)/2\). The normalization remains the original analytic continuation of the signed partition; no absolute/Pfaffian sampling law is introduced.

## Original clock derivatives

Use the periodic time weight from ODD_NATIVE_GROWING_DEGREE_SCREENING.md on the good complex disk. The complex shift is scalar diagonal and preserves the native AP seam and commutes with the weight; the good weighted inverse remains \(O(\beta)\), with cross block \(O(\beta e^{-c d/\beta})\). Both odd supports force a crossing by the same crossed-block Pfaffian interpolation. Good Pfaffian magnitude is at most \(e^{C V|z|}p(m)\). After adding the bad cofactor bound and dividing by the original complex \(Z(m+z)\), the holomorphic normalized clock obeys on the whole disk
\[
 |C_{IJ}(m+z)|\le C\beta^k\big(e^{-c d/\beta}+e^{-c'\beta^2}\big).
\]
Cauchy now gives the original real mass derivatives
\[
 |\partial_m^j C_{IJ}(m)|\le j! (C V)^j\,C\beta^k
                      \big(e^{-c d/\beta}+e^{-c'\beta^2}\big).
\]
For \(d\gtrsim N\), all fixed orders and even \(j=o(\beta)\) remain smaller than every inverse power of \(N\). Thus polynomial-strength mass-jet measurements within this screened strip do not furnish a nonzero separated critical odd signal. This does not prove analyticity on a disk of physical size \(1/\beta\), nor bound the derivative after division by the already superpolynomially small native \(G_0\). Extension to an outside-strip critical trajectory would require a genuine new normalized response estimate.

## Exact flat Wilson obstruction for normalized sensitivity

This is a flat comparator, not an interacting Haar result. On the common free periodic spatial Wilson transfer, each zero-spatial-momentum quasifree mode has gap \(E=|\log(1+m)|\) (the zero-momentum Wilson dispersion). Select one fixed canonical spin mode with three independent adjoint colors and the global color-singlet odd mark \(O=c_1^\dagger c_2^\dagger c_3^\dagger+\text{h.c.}\), using the fixed zero-momentum mode algebra on a mass-sign interval. Spectator occupations are unchanged. Every transition changes precisely these three mode occupations, so all contributing transfer pairs have the single absolute gap \(3E\). The ordinary AP trace contains both arcs and at least the ground-to-triple transition. A global singlet projection preserves that transition because of the adjoint determinant-one action, but is not the interacting local Gauss law.

For the exact normalized three-clock ratio \(r=M_1/M_0\) in AP_NATIVE_THREE_CLOCK_ODD_BAND.md, both even and odd periods therefore give
\[
 r(m)=\cosh(3q\log(1+m))-1,\qquad
 \partial_m\log(1+r)=\frac{3q}{1+m}\tanh(3q\log(1+m)).
\]
The odd midpoint reweight cancels in this ratio exactly. In the running bare mass window \(|m|\asymp\beta^{-1}\), the logarithmic slope has magnitude \(\asymp N\). Even in a putative low-gap window \(m=\gamma/N\) for fixed nonzero \(\gamma\), \(q/N\to\eta>0\), the unlogged \(\partial_m r\) has magnitude \(\asymp N\); at exactly zero its second derivative is \(9q^2\). Thus exact CAR, transfer positivity, keeping both arcs, same-source clocks, and division by the true vacuum do not in themselves imply a sub-\(N\) mass-response bound for this ratio. A critical normalized continuation needs cancellation/control of the actual transported source response, or bare-mass targeting at the \(1/N\) scale after identifying its actual shifted center. No such interacting cancellation or mass location is established here.
