# Exterior capacity and the opposite-chirality gap for local native overlap surgery

A clean gauge shell cannot, by itself, supply the opposite-chirality soft gap needed by compact exact-clock surgery. Even an exactly **flat** exterior can force four opposite-chirality slots to \(o(N^{-1})\), uniformly over every admitted modification confined to the proposed tube. The relevant additional datum is the global covariant AP holonomy, or an estimate that replaces its effect in the native exterior law.

## A general covariant energy bound

Use the native nearest-neighbor Wilson kernel \(X\) at negative Wilson mass \(-1\) in the convention \(D=(I+X|X|^{-1})/2\), \(|X|=(X^\dagger X)^{1/2}\). The spin temporal boundary remains AP; use the original adjoint signed shift \(T_\mu\) on every link and let \(\nabla^U_\mu=T_\mu-I\). The free identity constant cancels in \(X+I\), so the difference stencil and its adjoint give, with a fixed constant,
\[
 \|(X+I)u\|+\|(X^\dagger+I)u\|
 \le C \left(\sum_\mu\|\nabla^U_\mu u\|^2\right)^{1/2}.
\]
In particular this uses no smoothness of \(U\). For backward differences use unitarity of \(T_\mu\). The exact identities
\[
 2 D u=(X+I)u+X(|X|^{-1}-I)u,\quad
 \|X(|X|^{-1}-I)u\|=\|(I-|X|)u\|,\quad
 X^\dagger X-I=X^\dagger(X+I)-(X^\dagger+I)
\]
imply
\[
 \|D u\|\le C\left(\sum_\mu\|\nabla^U_\mu u\|^2\right)^{1/2}.
\]
For the second equality use the unitary polar factor, and for the estimate of \(|X|-I\) multiply the third identity by \((|X|+I)^{-1}\). The upper stencil norm is uniform. Admission supplies invertibility of \(X\). The GW and \(\gamma_5\)-Hermiticity identities imply \(D^\dagger D=(D+D^\dagger)/2\) and \([D^\dagger D,\gamma_5]=0\). Hence a \(k\)-dimensional pure-chirality trial space satisfying \(\|\nabla^Uu\|\le b\|u\|\) forces at least \(k\) actual singular slots, in that chirality, below \(Cb\). It does not require an approximate overlap sign.

## Spatial capacity and flat AP resonance

Let the surgery have support in a spatial ball of radius \(\rho=o(N)\), for arbitrary times, and assume \(1\ll\rho\). Choose a spatial cutoff \(\chi\) zero up to radius \(2\rho\), one beyond \(3\rho\), with discrete Lipschitz bound \(C/\rho\). In an arbitrary common frame, consider a flat commuting reference toron whose fundamental temporal holonomy is \(\exp(i\pi\sigma_3/2)\), with identity spatial links. A charged adjoint color line has temporal commuting holonomy \(-1\), which cancels the **physical** AP sign, so there are two covariantly constant charged colors with normalized constant-density modes in the signed shifts. For either chirality choose the four complex trial vectors obtained from these two colors and the two chiral spin components, multiplied by \(\chi\). They are exactly mutually orthogonal and their norms are bounded below uniformly. Every edge affected by the interior change has \(\chi=0\) at its endpoints. On exact toron exteriors, the derivative of any linear combination is consequently only the cutoff derivative. The annulus has \(O(N\rho^3)\) spacetime sites, each charged normalized mode has squared amplitude \(N^{-4}\), and each derivative costs at most \(C/\rho\). Thus for **every** linear combination
\[
 \|\nabla^U u\|\le \frac{C}{N}\sqrt{\frac{\rho}{N}}\|u\|.
\]
Any admitted interior filling has at least four such small slots in each chirality. A compact index-four insertion intended to have exactly four kernel modes in one chirality and no opposite kernel cannot have an opposite gap \(\ge c/N\) with \(c>0\) fixed on these exteriors. If a filling instead creates opposite exact modes, it already fails the required kernel identification. At \(\rho=N^{31/32}\) the obstruction gives the rate \(O(N^{-1-1/64})\). The example has exactly identity plaquettes on the frozen exterior, including any surrounding buffer outside the support, so any criterion based solely on these plaquette bounds misses it.

## Quantified nearby exteriors

For flat commuting torons with temporal adjoint charged phase \(\theta\) near \(\pi\), the AP carrier on each of the charged lines has phase per step of magnitude \(\operatorname{dist}(\theta,\pi+2\pi\mathbb Z)/N\). Spatial commuting holonomy phases can be included by choosing the corresponding nearest allowed carrier momentum in each spatial direction. Let \(\eta\) be the Euclidean norm of these four phase distances to resonance. Charged conjugate lines have equal distances. The same cutoff trials have an additional energy norm bounded by \(C\eta/N\). More generally put
\[
 \varepsilon_{\rm ext}^2=N^{-4}
 \sum_{\substack{e\ {\rm outside}\\{\rm the\ surgery\ support}}}
 \|\operatorname{Ad}(U_e)-\operatorname{Ad}(U_e^{\rm tor})\|_{\rm op}^2
\]
after choosing any common exterior gauge frame for the two fields. By the pointwise constant-density bound for the whole four-dimensional trial space, the mismatch adds at most \(C\varepsilon_{\rm ext}\|u\|\) to its gradient norm. It is also sufficient to sum over edges where an endpoint cutoff is nonzero, provided every such edge belongs to the frozen exterior. This yields the explicit four-slot bound in each chirality
\[
 C\left(\frac{\eta+\sqrt{\rho/N}}{N}+\varepsilon_{\rm ext}\right).
\]
This is stable on genuine neighborhoods at each finite cutoff; it does not give their normalized Gibbs probability. The missing estimate is support in the **original** exterior measure for a nonresonant opposite gap and the complementary literal clock localization simultaneously, not merely a local cap. The massive same-denominator sewing estimate applies once a useful exterior event is supplied; neither estimate assigns a score.
