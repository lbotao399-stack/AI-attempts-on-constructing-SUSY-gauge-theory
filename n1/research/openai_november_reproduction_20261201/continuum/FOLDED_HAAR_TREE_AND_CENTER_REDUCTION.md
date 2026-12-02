# Exact gauge-tree and center reductions for the direct clock enclosure

This is an exact finite-dimensional reduction of the *joint* polynomial
integrals in [the direct native enclosure](FOLDED_CLOCK_ENCLOSURE_REFINEMENTS.md).
It does not approximate the signed law or evaluate any native endpoint.

For the original scalar undivided row coordinates \(f_i\), vacuum
polynomial \(p\), and their pairwise products, only fully contracted
gauge-invariant observables are used. The plaquette Taylor product
\(S\) is also invariant. Choose a maximal tree of the connected
\(N^4\) graph. For each field, solve for a gauge rotation starting at a
root so that all tree links become identity. Conditional on tree links,
left and right multiplication on each remaining Haar link preserve
its independent Haar law. Thus every joint integral in the covariance
enclosure can be integrated exactly over the \(4V-(V-1)=3V+1\)
non-tree links after setting the tree to identity. The boundary seam
on the fermions is unaffected by this time-periodic gauge rotation.
Gauge-dependent intermediate row components may not be fixed before
their full contraction.

The independent remaining center signs can be integrated exactly
*before* the continuous quaternion moments. Write each plaquette
Taylor factor as \(S_p(q)=S_p^{\rm ev}(q)+S_p^{\rm odd}(q)\).
There is a center parity bit per active non-tree link. Multiplying
a selected fundamental plaquette by its odd part inserts its
boundary bit vector (symmetric difference on the remaining links).
The adjoint Wilson matrix, its vacuum Pfaffian and complementary
cofactors carry zero center parity, since adjoint links do not
see center signs. Each fundamental odd clover leaf carries its
plaquette boundary parity; genuine adjoint or even pieces instead
carry zero. For any row term with fixed parity vector \(r\), the
average over the independent center signs therefore retains exactly
those odd plaquette selections \(A\) satisfying
\[
 \partial A=r \qquad\text{over } \mathbb F_2
 \quad\text{on the non-tree links}.
\]
Products appearing in the common covariance use the sum of their
source parities before this test. On the tree-fixed graph a row
whose center vector has been lost by cancellation must be expanded
or split into parity components first. This is just character
orthogonality, not a restriction to a topological sector or an
approximation based on losing odd plaquettes.

Compute the remaining continuous integral of each parity-admitted
polynomial by the same \(S^3\) monomial moments. The procedure removes
the tree variables and gives an exact structural zero test in the
numerator and covariance contractions. It may leave exponentially
many parity-admitted plaquette subsets plus large continuous
tensor indices. No tractable \(36^4\) bound, nonzero signed margin,
or across-cutoff proof follows.
