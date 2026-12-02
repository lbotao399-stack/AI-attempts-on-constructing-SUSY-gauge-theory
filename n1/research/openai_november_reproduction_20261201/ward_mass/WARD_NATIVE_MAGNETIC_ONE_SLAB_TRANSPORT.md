# Native material variation in the one-slab magnetic source

Use the original Majorana magnetic clover of [the one-slab reduction](WARD_REFLECTED_SHELL_AND_ONE_SLAB.md). Transport the next spatial slice back by the actual temporal links. For any oriented spatial edge, its normalized matrix Hilbert–Schmidt difference satisfies
\[
\|U'_e-U_e\|_{\mathrm{HS}/\sqrt2}^2=2D_{0e},\qquad D_{0e}=1-\tfrac12\operatorname{ReTr}U_{0e}.
\]
Inverse orientations give the same bound by invariance of the norm under unitaries. Telescope a based spatial plaquette in its four factors. The projection onto the imaginary-quaternion coefficient \(b\) is contractive, giving
\[
|b(P'_p)-b(P_p)|^2\le 8\sum_{e\in\partial p}D_{0e}.
\]
For a clover in the common basepoint frame, \(f=\sum_p L_p b(P_p)\), weighted Cauchy–Schwarz gives \(\|f'-f\|^2\le8(\sum_p\|L_p\|)\sum_p\|L_p\|\sum_{e\in\partial p}D_{0e}\). For a stem the same proof uses \(2\) times the full transported product length instead of \(8\).

The material part of the CAR commutator kernel is \(Y(u,v)=B(u,v)\Delta M(u,v)\), with self-adjoint \(\Delta M\) and \((\Delta M)^2=\|f'-f\|^2 I\). The exact two-kernel estimate
\[
\|YB^{(N-2)/2}\|_{\rm HS}^2\le\|B\|^{N-2}\int du\,dv\,\|B(u,v)\|_{\rm HS}^2\|f'-f\|^2
\]
is positive and can use the local plaquette comparison above. Its normalization carries a factor \(\|B\|^{N-2}\operatorname{Tr}_h B^2/Z_N\). No volume-uniform bound of this factor or lower bound for the physical original current follows from the pointwise plaquette argument. To avoid this replacement one must bound the native weighted three-kernel quadratic form retaining both intermediate slices, as well as the separate Fock commutator.
