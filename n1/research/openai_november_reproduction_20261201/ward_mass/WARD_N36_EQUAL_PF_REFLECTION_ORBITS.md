# Physical AP reflection: identical oriented Pfaffian yet opposite \(P\); equal-action reflection-orbit averages still differ

Use \(N=36,m=-1/2\) and the genuine native antiperiodic fermion seam, as in WARD_N36_SAME_BOND_FIXED_FIELD_P.md. The only potentially nonidentity link is the direction-one link \(2\hat e_1\to 3\hat e_1\), allowed at each time \(t=0,\ldots,35\), with value \(q^{u_t}\), \(q=(399+40n)/401\), \(n\) a unit imaginary quaternion. Use the original full E/B clovers, both spatial sums divided by \(36^3\) per row, and average all 36 AP-lifted time origins **before** forming any determinant. We evaluate the physical time reflection \(u^R_t=u_{-t\bmod36}\), not a sign reflection of only one stencil coefficient.

## Exact sea invariance

On the fermion Hilbert space use antiperiodic extension \(f(t+36)=-f(t)\). The unitary \((\mathcal Rf)(t)=f(-t)\) interchanges the actual forward and backward temporal shifts, including both seam signs. With Hermitian Clifford frame let \(S=\gamma_1\gamma_2\gamma_3\), unitary, \(S\gamma_0S^{-1}=-\gamma_0\) and \(S\gamma_iS^{-1}=\gamma_i\) for \(i=1,2,3\). Therefore \(D(U^R)=S\mathcal R D(U)(S\mathcal R)^{-1}\) for the full charged and neutral Dirac operators; all temporal gauge links here are identity. The determinant is exactly invariant, not just the neutral determinant. Along the common path from the flat field to both profiles the original norm bound \(\|D_{\rm flat}^{-1}\|\le2\), \(\|\Delta D\|\le4\sin\epsilon\) gives invertibility for every time array with \(u_t\in\{-1,0,1\}\); the spatial change is block diagonal in time, so the count of nonflat times does not affect the norm. Each real Pfaffian remains on the positive flat sheet. Their squares are proportional to the identical complete Dirac determinant, hence the oriented Pfaffians agree **exactly** within each reflection orbit. The Wilson action is invariant under the same reflection; equality of Pfaffians between distinct orbits below is not assumed.

## Native row computation and orbit averages

The color axis is neutral under every transport, so the companion verifier retains the signed AP Fourier sum and exact literal clover profiles of the parent benchmark. With \(E_t=e_t,B_t=b_t\) the scalar clover profiles, reflection sends \(E_t\mapsto-E_{-t}\), \(B_t\mapsto B_{-t}\). Thus the periodic shape autocorrelations at each relative time \(h\) are invariant while the shape cross-correlations \(R_{EB},R_{BE}\) become \(-R_{BE},-R_{EB}\), respectively. In the original spin traces the \(EB,BE\) multipliers have opposite signs and are odd in spin. Consequently the center full-current vector \(c=(c_1,c_2)\), the spin-sum electric slope \(\tau_1\), and the spin-sum Ward slope \(s_1\) stay invariant on these reflected same-bond pairs. Only antisymmetric spin slope components can vary. Therefore on this family alone simultaneously averaging the original raw time-origin-averaged rows within a reflection pair gives the arithmetic average of the two divided determinants \(P=\det(\tau,s)\) and \(\widehat\delta=\det(c,\tau)\). This equality is independently checked by recomputing determinants of the mean rows; no general equality for determinants of averaged reads is being assumed. Since the two full Wilson weights and positive oriented Pfaffians coincide within each orbit, the same statement holds for their normalized equal-weight combination; if using undivided rows a common positive factor (squared in determinants) remains.

For the explicit array at times \(0,\ldots,35\)
\[
 u_A=(-1,0,-1,1,-1,-1,-1,-1,1,1,1,0,1,1,1,-1,-1,1,1,-1,-1,1,1,1,0,-1,-1,1,0,-1,0,1,0,-1,1,1),
\]
the individual rows give the following certified \((P,\widehat\delta)\), each after the common \(36^{-6}\) for the determinants:
\[
 U_A:\ (-3.321681902118216\,10^{-29},\ 2.196062761857522\,10^{-27}),\qquad
 U^R_A:\ (7.783246849354216\,10^{-30},\ 2.203368779040754\,10^{-27}).
\]
Thus the Wilson action, the complete oriented Pfaffian and the full center-current vector do not fix the numerator sign field by field, even after all 36 temporal origin averages and even with the determinant orientation positive on both fields.

There is also a distinct reflected orbit from
\[
 u_B=(-1,1,-1,-1,-1,0,-1,-1,-1,1,0,1,-1,-1,1,-1,-1,-1,-1,0,0,-1,-1,-1,1,-1,-1,-1,-1,-1,1,0,1,-1,-1,-1).
\]
The four Wilson actions all equal \(132(1-\cos\epsilon)+10(1-\cos2\epsilon)\) by literal oriented plaquette enumeration. The **orbit-averaged raw rows** give
\[
 A:\ (P,\widehat\delta)\simeq(-1.271678608591397\,10^{-29},\ 2.199715770449137\,10^{-27}),\qquad
 B:\ (P,\widehat\delta)\simeq(6.090518879476572\,10^{-27},\ 3.064784528326114\,10^{-27}).
\]
The exact outward integer enclosures for orbit-average \(P\), omitting \(36^{-6}\) and in units of \(10^{-48}\), are respectively
\[
 [-27681675322508115861065769562,-27681675322508115861065769560],\qquad
 [13257733913919115062801828517207,13257733913919115062801828517209].
\]
The two corresponding intervals for \(\widehat\delta\) are \([4788302433334313163410274753664,4788302433334313163410274753666]\) and \([6671368824906377325409661756179,6671368824906377325409661756181]\). The two orbit averages demonstrate that physical time-reflection symmetrization does not, even here, produce a sign dictated by Wilson action. Equal signed Pfaffian is asserted between the two partners within each orbit, **not** between the two separate orbit averages.

At either orbit all strict inequalities and the flat Pfaffian orientation persist in some Haar-open neighborhoods by finite-dimensional continuity; applying reflection to a first member's neighborhood gives its partner neighborhood with equal reflected Wilson–Pfaffian density and equal Haar volume. This gives nonzero local regions with the indicated reflection-orbit signs. It is not a global lower bound on either region's effect on the unrestricted determinant. In particular, parity, time-origin averaging, Wilson phase concentration, and positive Pfaffian alone do not compute the sought absolute or relative weights of these regions. No unrestricted ensemble Ward sign, tuned RG trajectory or score change is claimed.


For general link configurations, define the full gauge reflection by \(U_i^R(t,\mathbf x)=U_i(-t,\mathbf x)\) and \(U_0^R(t,\mathbf x)=U_0(-t-1,\mathbf x)^\dagger\); the same \(\mathcal R,S\) conjugation reverses the actual temporal covariant shift. The map preserves the product of normalized Haar measures and the Wilson action. The squared Pfaffians agree globally by the same determinant equality. The Pfaffian functions are real analytic on the connected finite manifold \(SU(2)^{4N^4}\), so equality near the invertible flat field extends to equality of the oriented Pfaffians everywhere, including their zeros. Thus this reflection is exactly measure-preserving for the original signed integral, not merely a symmetry of the restricted backgrounds. The simple straight arithmetic averaging of the two determinants is only claimed for the explicit same-bond profiles whose row components agree as stated above; on the full measure one must average the raw rows first.
