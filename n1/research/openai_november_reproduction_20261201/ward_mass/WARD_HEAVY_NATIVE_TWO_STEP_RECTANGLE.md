# Minimal exact rectangular AP readout for the native two-step Ward source

The normalization is fixed by stage41_physical_20261125/mass/physical_ward_reflection_and_spectrum.md, §4 equations (14)–(16). The original source \(B_{\sigma,X}\) for spin \(\sigma\), \(X=E,B\), includes **two complete transfer steps**, with boundaries one slice on either side of its center. Keep both electric half-clovers, original coherent row ordering, magnetic clover, and boundary factors. It depends on spatial lattice \(n^3\), \(\beta,m\), not the number of unmarked transfers. It is not a bare equal-time multiplication operator. Fixed \(m=-1/2\) gives \(\kappa=1/[2(4+m)]=1/7<1/6\) within the original positive-transfer domain; some quantitative estimates on sources elsewhere use a narrower cap.

Write \(Z(M)=\operatorname{Tr}_{\rm phys}T^M\) on the same spatial Hilbert space and with full Haar Gauss projection. If using two independently spatially summed marks, divide by \(n^3\) once, since unrestricted spatial translation converts the sum–point source to \(n^{-3}\) times sum–sum. This is not pointwise true on frozen fields. Use the exact coherent adjoint and native spin sign.

For \(n=36,t=12\), unmarked arc lengths are \(a=36-12-2=22,\ b=12-2=10\). For \(j=0,1,2\) the two rectangular moment options are
\[
 (A_j^{(a)})_{XY}
 =\frac{\operatorname{Tr}_{\rm phys}(T^{22+j}B_X^\dagger T^{10}B_Y)}{Z(36)L^j},
 \qquad
 (A_j^{(b)})_{XY}
 =\frac{\operatorname{Tr}_{\rm phys}(T^{22}B_X^\dagger T^{10+j}B_Y)}{Z(36)L^j}.
\]
The common matrix weight is \(\lambda_u^{22}\lambda_v^{10}\overline{B_X(v,u)}B_Y(v,u)\); the added absolute leg powers are \((\lambda_u/L)^j\) or \((\lambda_v/L)^j\). Each raw trace is on \(36^3\times(36+j)\) at exactly the same \(\beta=4\log36,m\), not \(\beta=4\log(36+j)\). Keeping the centers at 2 and 14 lengthens \(a\); moving the second center to \(14+j\) lengthens \(b\). Both strips stay away from the seam. Per-rectangle normalized values require the ratio \(Z(36+j)/(Z(36)L^j)\).

Any original centered derivative at that rectangle is \(\operatorname{Tr}[T^{a'-1}[B_X^\dagger,T^2]T^{b'-1}B_Y]/(2Z(36+j))\), with \(a'+b'+4=36+j\). Its sign and orientation stay fixed, but it is not a positive absolute-leg moment. No source contact arises since the full strips remain separated.

## Solver mapping

The existing majorana_elimination/heavy_ward_hirep.cpp adapter and pinned donor physical_period/ward.cpp at 375d6163 are square-only and give **fixed-field solves**, not full integrated data. A rectangular backend needs explicit independent extents \((N_t,n,n,n)\), site \(t+N_t(x+n(y+nz))\), strides \(1,N_t,N_tn,N_tn^2\), modulo the corresponding extent in each direction. Set AP minus only on forward \(N_t-1\to0\) and reverse \(0\to N_t-1\) fermion hops, never on gauge links or clover paths. Preserve spatial periodicity. The donor mixed uses of grid.side (spacetime neighbor sizes, seam check x mod side, side/3 center, volume/side, source site stride and n^3 average) must be explicitly split. HiRep's four-equal-header and divisible-by-three validations cannot be retained for the rectangular temporal extent. Any diagnostic heat-bath coloring must handle odd extent on any axis. Keep source/sink origin and guard rules in both normal and certify helpers. The source already averages over the whole spatial sheet, so do not divide twice.

A physical transfer implementation directly uses the same \(T,B_X\) for all three traces. PR105 at b4a66ceb (wilson_physical_flux_current/README.md §§4,6) already has independent temporal lengths on one spatial Hilbert space. Its geometric identities apply; its asymptotic quantitative source approximation rates must be checked against their actual cap/geometry assumptions, not imported as a certificate at heavy \(m=-1/2\) or \(N_t=36+j\). To execute and certify the rectangle, separately budget errors for all \(T,B_X\) and all \(Z(M)\), retaining original Pfaffian/physical Gauss normalization.

Associated JS replay: 15,060 exact checks of mixed-radix geometry, AP wrap, guarded locations and spectral/commutator trace identities. No unrestricted measurement or score gain.
