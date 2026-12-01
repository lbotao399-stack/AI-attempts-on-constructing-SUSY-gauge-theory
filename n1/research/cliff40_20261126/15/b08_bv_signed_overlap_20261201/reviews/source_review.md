# Independent review of the inside-clover Wilson identity

1 December 2026, Asia/Shanghai. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/acceptance`.
Issue 149, task `cliff40-15`, original Wilson–Majorana B08.3.
Input: `2168fa69d7deaceaffd9c669cf2d49ea534cd650`.

This is a distinct internal AI mathematical review of the calculation
by `/root/signed_source`. I did not author the identity or checker.
I requested the explicit same-color and Grassmann-degree clarification
in the local force-reduction test; the author incorporated it before
the final byte binding below. This review is neither external human
review nor formal proof-assistant certification.

## Complete field identity and physical contact

I read the complete manuscript and checker, including the inherited
noncommuting link fixture. Expanding the original Wilson operator
inside the full source and subtracting the transported curvature in
each temporal hop gives exactly the two shifted full currents, their
electric-minus-magnetic Clifford term, and the two temporal
transported-curvature differences of manuscript equation (2).
The Clifford matrices retain their order relative to the curvature.

Spatial summation by parts transfers the adjoint shift to the
curvature coefficient. Its constant-curvature part removes exactly
three copies of the current from the original \((m+4)\chi\).
Its remaining spatial differences have the stated negative sign and
the opposite forward/backward Clifford factors. The standalone
Clifford commutator in the earlier product expression is absorbed
in this reordered full expression; it was not discarded.

The antiperiodic continuation belongs to the gluino, while the
curvature continuation is periodic. The exact endpoint ratios under
exponential conjugation preserve the original seam. The proof does
not replace the seam by a translation-invariant circular weight.

For the two-source Grassmann integral, the full covariance on an
invertible chart is \(D_W^{-1}C^{-1}\). Left multiplication by
\(D_W\) gives the displayed coincident contact with the full
source matrices in their original order. After multiplication by
the Pfaffian this is a polynomial identity, extending to singular
charts without division. In particular, zero source-free Pfaffian
does not justify deleting nonzero source cofactors. Further source
insertions require all their Grassmann derivative contacts.

At the original disjoint gluino locations, the two-source Kronecker
contact vanishes. The adjacent gauge leaves of the clover do not
change those fermion locations. Equation (5) correctly retains the
Wilson equation insertion before the physical integral; equations
(6)–(7) use the polynomial contact after insertion. The resulting
two readout recurrences agree with the independently reviewed mass
calculation. Both temporal electric halves, full spinor outputs,
Majorana factors, and the original source and probe normalization
are preserved.

## Scope and verification of the force-reduction obstruction

The coefficient test retains the complete four-leaf clover and all
four spinor columns. At \(s=\pi/3\), the linear gauge equation
is satisfied exactly, while the central clover divergence is
\(-1/2\). The opposite gluino spatial momentum gives zero total
spatial source momentum; the spatial character is periodic when
six divides the period. The shared adjoint color makes the
gauge–gluino commutator zero at the relevant order.

The tested insertion has fermion degree one. The gauge force's
fermion-degree-two term cannot contribute to this coefficient with
polynomial Grassmann multipliers. This is a statement about a
local coefficient identity; it does not remove that term from an
integrated Ward identity.

The two full Wilson spinor matrices multiply to zero by
\(h^2=w^2+r^2\). The first clover matrix in equation (11)
squares to \(-I_4/2\), so is invertible. In the stated
nonnegative mass cap, the middle matrix has nonzero eigenvalues
\(1+m-\exp(E_{\rm f}+E_{\rm g})\) and
\(1+m-\exp(-E_{\rm f}-E_{\rm g})\); the first is negative
and the second positive. The last full matrix is nonzero.
Thus the entire insertion cannot vanish there. At zero mass the
exact complete squared matrix norm is

\[
\frac{574}{9}+\frac{32\sqrt{35}}3>0.
\]

This excludes the specifically stated local polynomial reduction
to gauge force, gluino equation, and terms of gauge degree at
least two. The temporal exponential is not asserted to be a
physical finite-torus eigenstate. A local coefficient identity can
be tested on a fixed interior slab and extended outside it, or
complexified as stated. The result does not exclude an integrated
Schwinger–Dyson identity with all differentiated sources, nor an
estimate for the full insertion in a physical source norm.

## Conditional averaging obstruction

The additional degree-one example is exact. With the original left
generator, \(D_1q_1=-q_0/2\). Haar symmetry makes the tilted mean
of \(q_1\) zero, while the full normalized partition function is

\[
Z(a)=\sum_{k=0}^{\infty}\frac{a^{2k}}{4^k k!(k+1)!},
\qquad Z'(a)>0\quad(a>0).
\]

For \(q_1+\epsilon\), the mean is \(\epsilon Z(a)\), while
the mean of its derivative is \(-Z'(a)/2\). Their squared ratio
therefore diverges as \(\epsilon\) decreases to zero through
positive values. The integrated amplitude stays nonzero at each
such value. This disproves a uniform derivative estimate at the
square of the integrated amplitude even at fixed degree one.
The positive weighted integral of the original square is a
different denominator, so the example does not contradict the
companion weighted-polynomial theorem.

Consequently that theorem requires an additional exact sewing and
derivative-location argument before it can control the original
physical current after interior integration. This observation does
not assign any value or sign to the actual physical insertion.
The example is analytic and adds no executable group.

## Checker and replay

I read all checker code. Its full source matrix has 192 input
columns, with all three adjoint colors and four spinor outputs.
The complete spatial sums give eight output rows on its two-time
fixture. All six full clovers remain. The three identity cases
retain the original seam and test the unweighted case and both
exact exponential orientations. Omitting either temporal or
spatial transported curvature is detected.

The independent eight-variable polynomial Gaussian check uses
nontrivial conjugation of four antisymmetric blocks. Its Pfaffian
is exactly \(30\) times its parameter. The signed Pfaffian
cofactors obey the undivided contact identity, including the
singular parameter value where the cofactor matrix is nonzero.
Both the disjoint zero contact and the nonzero coincident contact
are explicitly checked. This supplements the general polynomial
argument, without assuming an inverse on a singular chart.

The second exact group checks the full four-column force-reduction
test and its exact squared norm. I independently replayed the
final checker with `python3 -I -B`; it exited zero and returned
the saved passing result. The two declared primary groups are
accepted. Reviewer replay contributes no further group, and the
small link fixture is not an evaluation of the original physical
Haar integral.

## Accepted bytes and decision

Paths are relative to this packet. These byte counts and SHA256
hashes were independently computed after the requested clarification.
The executable and receipt were unchanged by that prose correction.

| File | Bytes | SHA256 |
| --- | ---: | --- |
| `source/complete_inside_clover_source_identity.md` | 15533 | `b848623ec8af0374660fb9702f9f4fa7f1768825a686d3bb0120f9ea3761ad64` |
| `source/verify_inside_clover_wilson_identity.py` | 11820 | `2c191eb036865f54b277717be308ba86b565332aaed2c079fed82df9a15ca67f` |
| `source/inside_clover_wilson_identity_receipt.json` | 1238 | `e615c780c3b2cb6454f31f35f392a2d634190d5c7338b88972e84742fab6012c` |

Accepted at the stated mathematical scope. No signed physical
insertion bound, original numerator endpoint, determinant margin,
or admissible mass sequence is supplied. The unchanged tuning
acceptance receives zero new credit.
