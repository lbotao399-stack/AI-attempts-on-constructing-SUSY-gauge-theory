# A spatially weighted covariance theorem on cubes

[Discrete proof](BRASCAMP.md) · [Verification](VERIFY.md)

Let \(I\) be any finite set and \(Q=[-r,r)^I\) with \(r>0\).
Use the probability measure proportional to \(e^{-V}dx\) on \(Q\).
Assume ambient \(C^2\) regularity of \(V\) and \(C^1\) regularity of
\(f,g\) at every point of the closed cube. For \(m_i>0\), let
\(M=\mathrm{diag}(m_i)\) and
\(E_m(f)=\mathbb E\sum_i m_i|\partial_i f|^2\).
Assume, with \(\kappa>0\), that throughout the closed cube
\[
       H_V(x)[Mv,v]\ \ge\ \kappa\,v^TMv\qquad(v\in\mathbb R^I).
\]
This asks for a lower bound on the symmetric part of the weighted
matrix. A lower bound on the unweighted Hessian alone suffices when
all the weights coincide.

In `ChargeLimit.Brascamp.Mesh` the following are proved for the
actual Lebesgue integrals, including positivity of the normalizer.

* [`Lower.covariance_bound`](ChargeLimit/NeumannClosure.lean)
  gives \(2\kappa|\operatorname{Cov}(f,g)|\le E_m(f)+E_{1/m}(g)\).
* [`Lower.product` and `Lower.poincare`](ChargeLimit/NeumannProduct.lean)
  give \(\kappa^2\operatorname{Cov}(f,g)^2\le E_m(f)E_{1/m}(g)\)
  and \(\kappa\operatorname{Var}(f)\le E_1(f)\) in the unweighted case.
  The product bound follows by a discriminant argument valid for zero energies.

## Route through a reflecting grid

1. [Tile the cube](ChargeLimit/NeumannCover.lean) in half-open cells
   of side \(h=2r/n\). At lower corners use \(w=e^{-V}\) and
   \(a_j(x)=\exp(V(x)-V(x+h e_j))\). These rates satisfy detailed
   balance on every active bond.
2. [Two mean value arguments](ChargeLimit/NeumannBend.lean) show
   \((a_j(x)-a_j(x+h e_i))/h^2\to \partial_j\partial_i V(x)\),
   also along moving sites approaching the boundary. Extend the rates
   across a face for this calculation. The grid itself has no wrap bonds.
3. [Compactness on the cube times the unit sphere](ChargeLimit/NeumannStrong.lean)
   and homogeneity give the [grid lower bound](ChargeLimit/NeumannLower.lean)
   with constant \(\kappa' h^2\) for any \(0<\kappa'<\kappa\)
   and sufficiently fine mesh. Inactive components of the testing vector
   are zero. Thus a permutation across a cut never contributes.
4. [Majorize the gradient sums](ChargeLimit/NeumannEnergy.lean) by
   including the nonnegative terms at inactive sites. After cancellation
   of mesh factors, [moving Riemann sums](ChargeLimit/NeumannRiemann.lean)
   give the continuous bound. Finally let \(\kappa'\uparrow\kappa\).

The mesh limit is taken separately in each finite dimension. Only the
constant in the resulting inequality needs to be uniform for a family
of lattice applications. The Hessian hypothesis on that family is a
separate obligation.
