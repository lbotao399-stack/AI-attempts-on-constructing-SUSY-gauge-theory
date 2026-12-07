# Exact separated clocks on the full Gaussian-loop charge-four patch union

C14, adjoint overlap, thermal antiperiodic fermions and unchanged smooth positive-type collar. Use the original main sequence \(N=32\cdot3^j\), \(\beta=3\log N/\pi^2\), \(b=N/32\), \(x_b=2/(b+1)\). This extends the previous fixed smooth exact-slice result to a union with the full microscopic Gaussian loop law, and obtains a two-sided comparison in the same massless vacuum units. The comparison is to the actual neutral sewing patches and does not replace their weights by the whole vacuum.

## Source and result

Let \(f,g\) be fixed smooth nonnegative spatial masks, each positive on some open set. For distinct exact lattice times \(t,s\), define \(F_t=Nf(x/N)\mathbf1_t\) and \(G_s=Ng(x/N)\mathbf1_s\) acting on the selected chirality. Use the original local chiral source with the established same-chirality contact subtraction. Its mixed coefficient at a contributing history is
\[
 W_{t,s}=x_b^2 p_{\rm red}[(\tau H_F)(\tau H_G)-\tau(H_FH_G)],
 \qquad H_F=E^*F_tE,\quad H_G=E^*G_sE,\quad
 \tau=\tfrac12\operatorname{Tr}_{\mathbb C}.
\]
It vanishes on all other strata; \(E\) is the paired isometry of the actual pure four-mode kernel, and \(p_{\rm red}\) is the physical reduced Pfaffian. The global factor \(x_b^2\) is included solely to compare with the original terminal source strength.

Take the actual main [Gaussian-loop charge-four union](../../overlap_adjoint_20261205/gaussian_local_charge_four_vacuum.md), with the same smooth seed, fast loops, common seam collars and thermally weighted neutral doubles. The theorem there allows any sufficiently small fixed thickening radius parameter \(c_*>0\); choose it small enough for these masks. Let \(\mathcal C_N\) and \(Z_1,Z_2\) be its charged union and its two actual neutral vacuum patch integrals with that same choice of \(c_*\), and \(Z_0\) the full original massless vacuum. There are constants \(0<c<C<\infty\), independent of \(N,t,s\) and of all microscopic pattern choices at sufficiently fine \(N\), for which
\[
 c\frac{\sqrt{Z_1 Z_2}}{Z_0}
 \le \frac{1}{Z_0}\int_{\mathcal C_N} W_{t,s}\,d\mu_\beta
 \le C\frac{\sqrt{Z_1 Z_2}}{Z_0}.
 \tag{1}
\]
In particular \(t=0,s=N/3\) needs no nearby-time smearing. The unconditioned original coefficient is nonnegative on the complement too, hence its lower bound follows from (1). Its upper bound does not follow from (1).

## Uniform exact-time traces of the lattice kernels

Let \(D\) be the fixed smooth charged seed at cutoff \(N\); \(P\) is its pure four-mode projection. Write \(D'\) for any charged history in the thickened union and \(B_N\) for its center pattern's site corrector from equation (2) of the main patch theorem. Its uniform pointwise difference from identity tends to zero, and it is invertible at large \(N\). These statements hold in the smooth bundle charts; changes of spin and color frame are unitary. For any unit vector \(u\in\ker D'\), set \(v=B_N^{-1}u\). The relative Dirac estimate and the thickening bound \(\|D'-D'_{\rm center}\|\le Cc_*/N\) imply, after absorbing the relative coefficient tending to zero,
\[
 N\|Dv\|\le C(\epsilon_N+c_*),\qquad \epsilon_N\to0.
\]
For \(w=(1-P)v\), the original smooth fifth singular gap and its discrete covariant first-derivative bound give
\[
 \|w\|+N\|\nabla_4 w\|\le C(\epsilon_N+c_*).
\]
Indeed \(D w=Dv\), and the full-Brillouin-zone bound is \(\|\nabla_4 w\|\le C(\|Dw\|+N^{-1}\|w\|)\); the patch theorem uses this bound for the smooth reference. Neither derivative estimate is applied to the rough history or to \(B_N\).

In unweighted lattice norms the elementary scalar trace inequality for the smooth AP parallel transport is
\[
 \max_t N\|w|_t\|_2^2
 \le \|w\|_2^2+2N\|w\|_2\|\nabla_4w\|_2.                              \tag{2}
\]
In fact \(a_t=\sqrt N\|w|_t\|_2\) is a periodic scalar despite the AP seam. Start at a time with \(a_t^2\) no greater than its time average; sum differences of squares and use \(|a_{t+1}-a_t|\le\sqrt N\|(\nabla_4w)|_t\|_2\) and Cauchy–Schwarz. This proof also includes the seam since its transporter is unitary. Thus the time trace of \(w\) is uniformly \(O(\epsilon_N+c_*)\). The unmasked traces of \(Pv\) are uniformly bounded by (2) and the same smooth derivative estimate. Multiplying back by \(B_N\) therefore only costs its pointwise supremum distance to identity; fast derivatives never enter the traces of \(u\).

For the exact continuum seed, restriction of a nonzero zero mode to each sampled open spatial mask at any real time is injective. Otherwise cut that solution to zero across the open slice; the zero full spinor trace gives no boundary term in the Dirac equation, and elliptic regularity and weak unique continuation force the whole mode to vanish. Compactness of the time circle and of the unit sphere of the fixed four-dimensional continuum kernel makes the lower trace bound uniform in the time. It transfers to the smooth lattice kernel uniformly at exact lattice sample times: on a contrary sequence first take strong \(L^2\) convergence of the piecewise-constant interpolation from the smooth reference's covariant difference bound and compactness. In each fixed smooth chart interpolate in time piecewise linearly and keep the spatial cell interpolation. This alters the \(L^2\) interpolant by \(O(1/N)\), preserves the exact sample rows, and yields a bounded temporal derivative. The Hilbert-space trace inequality obtained by integrating the derivative of the squared norm now gives convergence uniformly in time in \(L^2_x\) on smaller charts. A finite chart cover, including a signed AP seam chart, proves the claimed uniformity. The lattice limit remains a continuum unit zero mode by smooth spectral consistency. Multiplication by the smooth mask commutes with the unitary transitions.

Finally \(\|Pv\|\ge 1-o(1)-C(\epsilon_N+c_*)\). Choose \(c_*\) small compared with the two smooth mask trace margins, and \(N\) large. The error bound from (2) then proves \(H_F,H_G\) bounded above and bounded away from zero in quadratic form for *every* history of the thickened union, uniformly in both exact times. For positive quaternionic \(2\times2\) matrices, the contraction \((\tau A)(\tau B)-\tau(AB)=\tau[(\tau A\,I-A)B]\) is nonnegative and increasing in each argument. Consequently the mixed contraction is bounded above and below by fixed positive constants on this union. This gives \(W_{t,s}\asymp x_b^2p_{\rm red}\asymp x_b^2B\) pointwise, where \(B\) is the existing terminal detection coefficient and its detection factor is bounded below on this same union. Equation (1) follows from the original sewing comparison. Using a smaller common \(c_*\) is allowed in that theorem and changes both neutral partners consistently, with no factor from counting microscopic configurations.

This is cutoff-uniform detectability in the original rough patches, not their prevalence. A bound \(\sqrt{Z_1Z_2}/Z_0\gtrsim1\), or another argument for a nonvanishing fully normalized continuum source at the original clocks, remains open. This even chiral source does not prove a positive-time odd X3 insertion or a supersymmetry Ward limit.

## Independent review and finite algebra checks

A separate derivation used scalar norm telescoping \(\sup_t\sqrt N\|w|_t\|\le\|w\|+N\|\nabla_4 w\|\), verified that the AP and bundle gauge seam contributes a unitary transport, and confirmed that no derivative of the fast site corrector enters. The two-mask conclusion then follows with any sufficiently small common thickening parameter in the original patch theorem. As exact finite regression checks, 120 integer AP scalar-trace fixtures satisfied (2) after squaring its nonnegative excess, and 11,760 integer positive two-state fixtures verified the upper and lower mixed-trace comparison. These check the finite algebra, not the continuum gap or the thermodynamic measure.


## The prescribed common subcollars are too thin in vacuum units

The original patched union has a fixed positive physical-width subcollar at each cut and prescribes a single center pattern there. Every fundamental link in the interior of that subcollar is within \(r_N=[(1+\beta)N^4]^{-1}\) of its prescribed fine center. This is also a gauge-invariant restriction at a selected set of at least \(cV\) edge-disjoint plaquettes wholly inside the subcollar: their scalar \(\tfrac12\operatorname{Tr}U_p\) is in an interval of length at most \(8r_N\) about the center's value, by telescoping its four unitary link factors. To select the plaquettes, start from all of one orientation in a fixed smaller collar and greedily discard those sharing an edge with each selection; the exclusion degree is bounded. The bound therefore also holds after arbitrary site-gauge saturation of the union.

Under product link Haar the selected plaquette holonomies are independent Haar \(SU(2)\) variables, since their links are disjoint. The invariant scalar Haar density is \((2/\pi)\sqrt{1-x^2}\) on \([-1,1]\). Thus even the gauge-saturated union has Haar mass at most \((C r_N)^{cV}\). The same argument applies to each of the two neutral outputs, with its own fixed center pattern. Remove the scalar \(e^{6\beta V}w(1)^{6V}\) consistently from every gauge integral. In those units each original gauge weight is at most one by the convolution Cauchy–Schwarz bound \(w(U)\le w(1)\), and the massless Pfaffian and \(p_{\rm red}\) are at most one. The exact-slice coefficient has at most a polynomial prefactor in \(N\) by the operator norms of its masks. The denominator in these same units satisfies \(Z_0\ge \exp[-C V(1+\log\beta)]\): the main massless relative pressure compares it with \(p(1)Z_{\rm gauge}\), the free logarithmic Pfaffian is \(O(V)\), and restricting independent links to balls of radius \(c/\sqrt\beta\) gives \(Z_{\rm gauge}\ge \exp[-C V(1+\log\beta)]\).

Hence on these **specific** cutoffs and fixed-width, fixed-pattern tiny collars,
\[
 Z_1/Z_0,\quad Z_2/Z_0,\quad
 Z_0^{-1}\int_{\mathcal C_N}W_{t,s}\,d\mu_\beta
 \ \le\ \exp[-c'V\log N] .
\]
Here \(Z_1,Z_2\) on the display are the two neutral sewing patch integrals, not the pure gauge partition used in the denominator proof. This explains why improving the trace alone cannot turn the joined chart into a cutoff-uniform full source ratio. Any replacement must use adaptive or much larger seam supports, or a comparison with a common law that does not condition extensive collars to precision \(N^{-4}\). The result does not bound either the broader charged sector or the unrestricted exact-clock source from above.
