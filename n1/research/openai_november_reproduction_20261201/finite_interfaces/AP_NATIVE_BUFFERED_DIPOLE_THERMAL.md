# Buffered native AP thermal pins: dipole gain and original marked curvature bound

Keep the genuine **static** Wilson–Majorana \(S=S_U>0\) of AP_NATIVE_COVARIANT_DIPOLE_SPECTRAL_DENSITY, with original temporal AP seam and no spatial phase change. The free mass comparator is at the same bare mass, \(|m|\le1/2\); in particular \(m=\mu/N\) of either sign is allowed. In the doubled one-body coefficient convention where the repeated positive whole transfer induces \(S\), the unmarked ordered AP thermal kernel is
\[
 K_\ell(S)=S^{-\ell}(I+S^{-N})^{-1},
 \qquad \delta N\le\ell\le(1-\delta)N,\quad 0<\delta<1/2 .
\]
Using the opposite Nambu ordering replaces \(S\) by \(S^{-1}\), equivalently \(\ell\) by \(N-\ell\), with identical estimates. This is the normalized two-point function before any separate source contact/Hamiltonian normalization; it follows from the one-mode thermal geometric occupation formula and the actual Nambu diagonalization. In particular \(K_\ell\) is positive (as a coefficient matrix), including contributions \(1/2\) at exact zero energy. Positivity here is not a claim on collision counterterms or the full graded OS hierarchy.

## Native thermal contraction preserving the bandwidth gain

Write \(B=S-I\), with native spectrum \(S\in[1/128,128]\). On any eigenvalue \(s\), \(0<K_\ell(s)\le e^{-\delta N|\log s|}\le e^{-(\delta/128)N|s-1|}\); the two regimes \(s\ge1\) and \(s\le1\) correspond to the two true AP images. Thus for any pin \(v\),
\[
 \langle v,K_\ell(S)v\rangle\le n\int_0^\infty e^{-nu}
      \langle v,\mathbf1_{[-u,u]}(B)v\rangle\,du,\quad n=(\delta/128)N.
\]
The identity at the right is the layer cake for \(e^{-n|B|}\), retaining all low-energy modes and no artificial gap. It holds even for fixed fields with an arbitrary number of exact zero modes.

At unit site pins \(e_x\) and covariant dipole pins \(d_x=(T_i-I)e_x\) define \(a_R=N^{-1}+\log(2+R)/R\) for an available weak-link patch of radius \(R\) around the pin (use just \(a_R=N^{-1}\) for globally weak links), with \(\eta\) the genuine local sup link disagreement in the controlled gauge. Constants may depend on \(\delta\). By integrating the earlier band entry estimates, with \(\rho=a_R+\eta\), one gets, for \(0<\rho\le1/2\),
\[
 V_e:=\langle e_x,K_\ell e_x\rangle\le C_\delta \rho^3,\qquad
 V_d:=\langle d_x,K_\ell d_x\rangle
 \le C_\delta[\rho^5+\eta^2\rho^3\log^2(2/\rho)].
\]
For example \(r=\max(u,K\eta+N^{-1},K'\log(2+R)/R)\) is comparable to \(u+\rho\). The logarithm in the band can be bounded by \(C\log(2/\rho)\) on \(r\le1\); the integrals of \((u+\rho)^j\) against \(ne^{-nu}\) are \(O_\delta(\rho^j)\) because \(\rho\ge N^{-1}\). The part where \(r>1\) is exponentially small if the threshold is small (choose \(\rho\) below a fixed small constant absorbing \(K,K'\)); otherwise the trivial pin norm bound is absorbed into the constants. For general \(\rho\) retain the norm bounds \(1,4\). Cross entries at possibly distinct sites satisfy \(|\langle v,K_\ell w\rangle|\le\sqrt{V_vV_w}\) by positivity; the two site gauges may be independent because the statement concerns the magnitudes of the actual covariant pins. In particular globally weak \(\eta=O(N^{-1})\) gives \(O(N^{-5}\log^2 N)\) for two dipoles and \(O(N^{-4}\log N)\) for site–dipole. For the physical divided dipole multiply by \(N\) for each dipole slot. This is an actual buffered coefficient bound, not just its low-band projector nor an approximation by a scalar kinetic operator.

## Average under the original absolute mark without gauge independence

On each contractible patch put \(\eta\le C R\kappa_R\) by the earlier coordinate axial gauge, with true curvature \(\kappa_R=\max_p\|\operatorname{Ad}(U_p)-I\|\). Let the same original positive mark \(\nu\) have \(\nu(1)\le C_M\) and \(\int V_p\,d\nu\le C_M B\) for every (original spatial) plaquette in the relevant patches. This can be a whole-history mark, but this particular contraction is the native **static** repeated transfer for each tested spatial field, not an approximation to a nonstationary ordered history. A signed mark dominated by \(\nu\) is allowed only for absolute comparison.

Fieldwise, using the trivial norm bound for \(R\kappa_R\gtrsim1\), the first and fifth power estimates imply
\[
  V_e\le C_\delta\bigl[a_R^3+R^2\kappa_R^2\bigr],
 \qquad
  V_d\le C_\delta\bigl[a_R^5+R^2\kappa_R^2\bigr].
\]
Indeed if \(b=R\kappa_R\le1\), \((a_R+b)^5\le C(a_R^5+b^2)\), and the squared-log term \(b^2\rho^3\log^2(2/\rho)\) is bounded by \(Cb^2\) in the range under consideration. Since \(\kappa_R^2\le8\sum_{p\in\mathrm{patch}}V_p\), genuine one-plaquette moment control gives respective averages \(CC_M(a_R^3+R^5B)\) and \(CC_M(a_R^5+R^5B)\). Thus choose \(R\asymp B^{-1/10}\log(2/B)^{1/2}\) for a dipole whenever it lies in \([2,N/4]\); apart from the \(N^{-5}\) term its averaged bound is \(O_\delta(C_M B^{1/2}\log(2/B)^{5/2})\). The earlier optimized onsite bound \(O_\delta(C_M B^{3/8}\log(2/B)^{15/8})\) is unchanged. Positive-measure Cauchy–Schwarz bounds mixed absolute averages by the geometric mean of the independently chosen site and dipole bounds; no independence of plaquettes, pins or exteriors is needed. Neither log-coupling moments nor this inequality prove the tight physical-scale interacting gradient norm, time-dependent marked AP pairs, OS continuum, or score.

Replay checks native AP reciprocal-seam and positivity inequalities on exact rational energies \(s\), exact discrete spectral-tail summation, and the algebraic balance of the patched scale powers and the signed domination inequality on rational examples. Rotor/gauge validity, functional calculus and patch comparison are analytic rather than inferred from those fixtures.
