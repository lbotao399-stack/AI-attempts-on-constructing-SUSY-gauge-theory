# Full background derivatives on the periodic lattice

[Finite polynomial determinant](LOOPDET.md) · [Face Hessian](WILSONFACE.md) · [Completion](REGULATOR.md) · [Verification](VERIFY.md)

[`full_loop`](ChargeLimit/GXLoop.lean) identifies the mixed derivative
of the complete finite matrices with the vector and ghost trace. The
matrix entries retain the link exponentials, the Wilson second variation
and the inverse of the background-dependent massive ghost. This makes
the preceding polynomial determinant calculation independently testable.

## Finite background

Use \(p_k=(2\pi/N)\operatorname{label}(k)\) and \(w=2\pi d e_j/N\)
for any \(d\in\mathbb Z\). Write \(\chi_v(a)\) for the wave at site
\(a\) with phase \(e^{iv}\), with the common origin fixed by
`opposite N`. The charged modes have \(\ell=2,-2,0\). In direction
\(i\) insert \(y\chi_w+x\chi_{-w}\), with two independent real
amplitudes. This is a complexified Cartan background. The inner
derivative below is with respect to \(y\).

[GXCharacter](ChargeLimit/GXCharacter.lean) proves orthogonality
for **periodic** modes by cancelling a common half-step from two
antiperiodic waves. For each local kernel \(H\) use the full projection
\[
 \frac{1}{N^4}\sum_a \overline{\chi_{p_b}(a)}\,\chi_{p_k}(a)
 H(p_b,p_k,w, y\chi_w(a),x\chi_{-w}(a)).
\]
[GXFourier](ChargeLimit/GXFourier.lean) and [GXProject](ChargeLimit/GXProject.lean)
differentiate this projection. The flat and mixed terms are diagonal
in momentum. The single insertions land on \(k\pm de_j\) modulo \(N\).
All four derivatives are computed even if these channels coincide.

* \(W\) uses the [polarized Hessian of the Wilson face](WILSONFACE.md),
  summed over plaquette orientations.
* \(R\) uses the charged neighbor
  \(1-e^{i\ell(y\chi_w+x\chi_{-w})\delta_{ai}}e^{ip_{k,a}}\)
  in component \(a\), with the waves evaluated at the link origin.
  Its reversed partner is \(R^\sharp(x,y)=R(y,x)^*\).
  Reversing the waves before taking the adjoint implements the
  complexification of the real-background adjoint.
* For mass \(h\ne0\) let \(G=R^\sharp R+h^2I\), \(T=h^2G^{-1}\),
  \(S=I+T+T^2+T^3\), and
  \(Q=W+RS^2R^\sharp+h^2(T^3\otimes I_4)\).
  See [GXAssembly](ChargeLimit/GXAssembly.lean) and
  [GXComplete](ChargeLimit/GXComplete.lean).

## Differentiation

For \(D\) equal to either \(Q\) or \(G\), define
\(E_D=\log|\det D(x,y)/\det D(0,0)|\).
[`regular`](ChargeLimit/GXRegular.lean) gives a joint neighborhood of
\((0,0)\) with nonzero determinants for all colors. [GXData](ChargeLimit/GXData.lean)
records actual derivatives, including differentiability in \(y\)
for every \(x\) sufficiently near zero. The [product](ChargeLimit/GXComposition.lean)
and [inverse](ChargeLimit/GXInverseJet.lean) proofs preserve both
intermediate shifts. [GXJacobi](ChargeLimit/GXJacobi.lean) works with
the full matrix functions.
The result is
\[
 \left.\partial_x\partial_y\sum_{\ell}
       \left(\tfrac12 E_Q-E_G\right)\right|_{0,0}
  =\sum_k \mathrm{total}_{ij}(1,h,p_k,2\pi d/N).
\]
[`same`](ChargeLimit/GXLoop.lean) proves exact equality with the
derivative of the [polynomial pencil](LOOPDET.md). This is a
finite-dimensional determinant calculation for the specified massive
completion. Its identification with the effective action of many
successive constrained integrals would need a separate comparison.
