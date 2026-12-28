# Local Pfaffian sublevels in the original compact envelope law

Use the original adjoint Wilson–Majorana operator on a finite four-dimensional
torus whose sides are at least two. Allow the thermal seam, the original coordinate-linear Grassmann source,
and either sign of the real mass. Take \(\beta\ge0\). Let \(J\) be a fixed nonempty set
of positive oriented links, \(r=|J|\), and fix all links outside \(J\). Write
\(p=\operatorname{pf}(CD_W)\) and let \(p_I\) be its coefficients for that linear source,
including all coordinate saturation sectors. Define
\[
M=\max_I 2^{-|I|}|p_I|,
\qquad
d\nu_W=Z_W^{-1} W(U)e^{-\beta S_W(U)}\,dU,\quad
W=M\ \text{or}\ |p|,
\qquad
S_W=\sum_{\square}(1-\tfrac12\operatorname{Re}\operatorname{tr}U_\square).
\]
All statements below are conditional on the fixed exterior links, whenever
the conditional denominator is positive. A norm with subscript \(J,\infty\)
is the supremum over the original compact \(J\)-link slice.

If \(f\) is any nonzero polynomial on the slice of degree at most two in the
entries of each adjoint link separately, set \(F_f=\|f\|_{J,\infty}\).
Complex coefficients are allowed. With \(d=4r\) and
\(s=\min\{1,(12r\beta)^{-1/2}\}\), taking \(s=1\) at \(\beta=0\), there is an
explicit \(A_r\) such that
\[
 \nu_M\{|f|\le\epsilon F_f\mid U_{J^c}\}
 \le \min\{1,A_r s^{-7r}\epsilon^{1/d}\}.
 \tag{1}
\]
This includes \(f=p\), any nonzero saturation coefficient, and Pfaffians
obtained by adding an exterior-measurable fixed skew matrix to \(CD_W\).
For \(W=|p|\) and \(f=p\) the right side improves to
\(\min\{1,A_r s^{-7r}\epsilon^{1+1/d}\}\).
The constants are independent of the fine volume, the exterior links,
the mass, the saturation set and the absolute size of the coefficients.

## Why the adjoint link degree is two

Fix one link \(e=(x,\mu)\), joining \(x\) and \(y\). In the Majorana
matrix all its variable entries are the \(xy\) block
\(S_\mu\otimes R_e\) and its negative transpose in the \(yx\) block.
Here \(R_e=\operatorname{Ad}(U_e)\in\mathrm{SO}(3)\), and \(S_\mu\) is the
rank-two Wilson spin projector multiplied by the fixed charge matrix
and the scalar hopping/seam factors. The rest of the matrix is independent
of that link. In the Grassmann exponential, the coefficient with exactly
\(a\) copies of this directed \(xy\) term is a minor of
\(S_\mu\otimes R_e\). Equivalently it is a matrix entry of the corresponding
exterior power, with fixed signs depending only on ordering. Independent
fixed changes of basis on the two spin spaces turn the nonzero part into
two copies of \(R_e\). Its \(a\)-th exterior power is a direct sum over
\(\ell_1+\ell_2=a\) of
\(\bigwedge^{\ell_1}R_e\otimes\bigwedge^{\ell_2}R_e\).
The powers \(\bigwedge^0R_e,\bigwedge^3R_e\) equal one,
\(\bigwedge^1R_e=R_e\), and \(\bigwedge^2R_e\) is \(R_e\) under the
fixed Hodge isometry. Every such entry is therefore of degree at most two
in \(R_e\). The same expansion works in the presence of arbitrary fixed
Grassmann insertions or an additional fixed skew term. This argument can
be applied to each link before multiplying its coefficient by the other
link factors in the Grassmann exponential. The joint degree claim is
therefore simultaneous in all link variables. It depends on keeping
all minors and does not use inverses or exclude zero modes.

## A cap sublevel bound for adjoint link polynomials

Use the angular metric on the unit quaternion three-sphere, and let \(C_R\)
be a closed spherical cap of radius \(0<R\le\pi/2\) about any center.
Along a unit-speed great circle \(q(t)=q(0)\exp(tX)\), every matrix entry
of \(\operatorname{Ad}(q(t))\) is a linear combination of \(1,e^{2it},e^{-2it}\).
A function of adjoint link degree at most two thus satisfies
\[
 f(q(t))=e^{-4it}P(e^{2it}), \qquad \deg P\le4,
 \tag{2}
\]
on each such circle. This is true for complex coefficients and with
any other link variables frozen.

Put \(F=\|f\|_{C_R,\infty}>0\) and choose a maximizer \(x\in C_R\).
A ray from \(x\) meets the cap in an interval of length \(\ell\le\pi\)
by geodesic convexity, up to endpoints of zero measure. Let \(E\) be the
subset where \(|f|\le\epsilon F\) and let \(m\) be its interval length.
If \(m>0\), five points of \(E\) can be chosen with pairwise separation
at least \(m/12\) on the circle of circumference \(\pi\). Each chosen
point excludes an arc of length \(m/6\), so four choices cannot
exhaust \(E\). The corresponding nodes \(e^{2it_j}\) have chord
separation at least \(m/(3\pi)\) and distance at most \(2\ell\)
from \(1\). Interpolating \(P(1)\) at the five nodes gives
\(1\le5\epsilon(6\pi\ell/m)^4\) using (2). The polar volume element is
\(\sin^2 t\,dt\) times angular measure. Its maximum times \(\ell\) is
at most eight times its integral on \([0,\ell]\): use
\(\sin t\ge 2t/\pi\) for \(\ell\le\pi/2\), and integrate on
\([0,\pi/2]\) for longer intervals. Integrating the ray estimate proves
\[
 \frac{\mu(C_R\cap\{|f|\le\epsilon F\})}{\mu(C_R)}
 \le C_1\epsilon^{1/4},\qquad C_1=256,
 \tag{3}
\]
where \(\mu\) is normalized Haar measure.

For concentric caps, interpolate (2) along rays from the center at
\(t_j=js/4\), \(0\le j\le4\). For \(0<s\le R\le\pi/2\) the nodes have
chord separation at least \(s/\pi\), and each has distance at most
\(2R\) from the evaluation point \(e^{2it}\), \(0\le t\le R\).
This proves
\[
 \|f\|_{C_R,\infty}\le C_0 (R/s)^4\|f\|_{C_s,\infty},
 \qquad C_0=5(2\pi)^4.
 \tag{4}
\]

For a product of \(r\) caps, (3) holds with \(rC_1\epsilon^{1/(4r)}\).
Indeed freeze the last variable at a joint maximizing point. Apply
induction to the slice with \(r-1\) variables at level
\(\epsilon^{(r-1)/r}\|f\|_\infty\). On its complement the sup over the
last variable is larger than that level, so the conditional Haar
sublevel in the last variable is at most \(C_1\epsilon^{1/(4r)}\).
The bound follows by integration. This argument uses conditional
product Haar on the caps before putting back the coupled action
and the Pfaffian weight. Since all link polynomials considered are
even in each unit quaternion, the global Haar sublevel estimate
follows by taking one hemisphere per variable.

## Conditional normalization with polynomial coupling cost

Choose the cap centers to minimize \(S_W\) on the fundamental slice,
and put \(w_*=\exp(-\beta\min S_W)\).
A point in the product of radius-\(s\) caps can be reached along
geodesics with generator norms at most \(s\) on each link. The first
derivative of the action is zero at the minimum. Differentiating the
ordered quaternion product twice bounds the absolute second derivative
of each normalized plaquette price by the square of the sum of the
generator norms on its varying links. Each plaquette has at most four
varying factors and each link is incident to at most six plaquettes.
Thus the total second derivative is at most \(24rs^2\), giving
\(e^{-\beta S_W}\ge e^{-1}w_*\) on this cap product for the chosen \(s\).

Write \(F_W=\|W\|_{J,\infty}\). Some weighted saturation coefficient
attains \(F_W\) when \(W=M\), and \(p\) attains it when \(W=|p|\).
Apply (4) successively to that coefficient in each link, from its
radius-\(s\) cap to the hemisphere. The sup of the coefficient in the
cap product is at least \([s^4/(C_0(\pi/2)^4)]^r F_W\).
The product-cap sublevel estimate leaves at least half the relative
volume with absolute value at least \((2rC_1)^{-4r}\) times that
cap supremum. A single cap has Haar mass
\((2/\pi)\int_0^s\sin^2t\,dt\ge c_Hs^3\), \(c_H=8/(3\pi^3)\).
This gives
\[
 \int W e^{-\beta S_W}\,dU_J \ge c_r s^{7r} F_W w_*,
 \qquad
 c_r=\frac{c_H^r}{2e[C_0(\pi/2)^4]^r(2r C_1)^{4r}} .
 \tag{5}
\]
In particular the lower bound uses the correct lift of every link in
the fundamental gauge action, even when another lift has a different
action. Using \(W\le F_W\), \(e^{-\beta S_W}\le w_*\), and the global Haar
estimate on the sublevel gives (1) with \(A_r=rC_1/c_r\).
When \(W=|p|\) and \(f=p\), the numerator also has the factor
\(\epsilon\) from \(|p|\le\epsilon F_W\).

## A uniform one-link bound at the actual staple width

For one varying link \(e\), write its Wilson action as
\(S_W(q)=a-\langle b,q\rangle_{\mathbb R^4}\), with \(b\) the fixed
quaternion staple sum. The lattice side assumption ensures that a
plaquette uses a varied link at most once. Put \(B=\beta|b|\),
\(s_e=(1+B)^{-1/2}\), and take the cap center \(q_*=b/|b|\) when
\(b\ne0\), arbitrary otherwise. Write \(F_e(f)=\|f\|_{C_{s_e},\infty}\).
There is an absolute constant \(A\), uniform in \(\beta\), the staple
and the remaining links, such that
\[
 \nu_M\{|f|\le\epsilon F_e(f)\mid U_{\{e\}^c}\}\le A\epsilon^{1/4}.
 \tag{6}
\]
Under \(\nu_{|p|}\) the bound for \(f=p\) has exponent \(5/4\).
For any nonzero link polynomial \(p_0\) of the same degree, the same
respective bounds hold for the event
\[
 |f/p_0|\le \epsilon\, F_e(f)/F_e(p_0),\qquad p_0\ne0 ,
 \tag{7}
\]
with \(f=p\) in the absolute-Pfaffian case.

To verify these uniform estimates, the gauge weight of a point at
angle \(t\) from \(q_*\) is \(w_*\exp[-B(1-\cos t)]\). For \(t\le s_e\)
it is at least \(e^{-1/2}w_*\). A coefficient attaining \(F_e(W)\),
followed by (3) and the cap volume lower bound, gives denominator
at least \(c\,w_*s_e^3 F_e(W)\) with an absolute \(c>0\).
For the numerator, work in the hemisphere \(t\le\pi/2\), doubling
the bound to include the antipodal lift whose gauge weight is no
larger. Split the hemisphere into the inner cap and annuli with
\(2^{j-1}s_e<t\le R_j=\min(2^j s_e,\pi/2)\), for \(j\ge1\).
By (4), \(W\le C_0 2^{4j}F_e(W)\) on each cut, including the inner
cap \(j=0\). The volume of \(C_{R_j}\) is at most \(C 2^{3j}s_e^3\).
On the event in (7), (4) bounds \(|f|\) by
\(C_0 2^{4j}\epsilon F_e(f)\), also an upper bound on the event in
(6). As \(\sup_{C_{R_j}}|f|\ge F_e(f)\), (3) adds the volume
factor \(C_1 C_0^{1/4}2^j\epsilon^{1/4}\).
When \(W=|p|\) and \(f=p\), the pointwise weight on the event has
the extra \(\epsilon\).
For \(B\ge1\), the annular gauge factor is at most
\(\exp[-4^{j-1}/\pi^2]\) since \(1-\cos t\ge2t^2/\pi^2\) and
\(Bs_e^2\ge1/2\). This dominates the factor \(2^{8j}\) in the
numerator sum. When \(B<1\), \(s_e>1/\sqrt2\) and there are at most
two annuli. These bounds give \(A\) independent of \(B\).

Taking the same annular upper bound without a sublevel condition gives
\[
 c\,w_*s_e^3 F_e(W)\le \int W e^{-\beta S_W}\,dU_e
 \le C\,w_*s_e^3 F_e(W)
 \tag{8}
\]
with absolute \(c,C>0\). In particular the conditional ratio of the
envelope and absolute Pfaffian normalizers is bounded by
\(C/c\) times \(F_e(M)/F_e(p)\). This involves the same Wilson staple
and requires the nonzero absolute denominator.

## Low-mode consequences

On the absolute-Pfaffian law, the negative first moment of
\(|p|/F_p\) on each nonzero \(r\)-link slice is at most
\((d+1)(A_r s^{-7r})^{d/(d+1)}\). This follows by integrating the
sublevel bound with exponent \(1+1/d\). In the envelope law
the corresponding negative moments hold for exponents strictly
below \(1/d\). At one link the analogous moments for the staple-width
scale \(F_e(p)\) have bounds independent of the coupling.
The original Wilson coupling has \(\beta=4/g^2\), so the costs of
the global slice comparisons are polynomial in \(g^{-1}\) at fixed \(r\).

For the [low-mode defect ratio][defect] with a lift fixed on a slice,
let \(p_0\) be its reference Pfaffian. The unscaled event
\(|p/p_0|\le\epsilon\) with \(p_0\ne0\) on a fixed \(r\)-link slice
has conditional envelope probability at most
\(\min\{1,A_rs^{-7r}(\epsilon/\delta_J)^{1/d}\}\), with
\(\delta_J=F_p/\|p_0\|_{J,\infty}>0\).
At one link (7) yields \(A(\epsilon/\delta_e)^{1/4}\) using
\(\delta_e=F_e(p)/F_e(p_0)>0\).
For thermal free links, \(p\ne0\) at all \(m\in(-1,0)\), by the
free Fourier symbol. Analyticity then implies \(F_p>0\) for almost
every exterior at each such mass, since the zero set of the
full nonzero real-analytic Pfaffian has Haar measure zero.
The useful lower bounds on these relative scales, the event that a
selected lift can be held fixed on the slice, the parity of the
reference ratio and the dependence on growing \(r\) still require
separate estimates. The signed physical normalization remains open.

[defect]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b8aad8f5efdb52d48aed070e69dc8ea422973635/n1/research/stage45_wilson_defect_modes_20261128/defect_island_elimination.md
