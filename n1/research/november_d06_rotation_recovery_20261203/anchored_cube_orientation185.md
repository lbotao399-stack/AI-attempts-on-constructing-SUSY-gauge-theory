# R185: the stored bracket is not exactly permutation covariant; a cubically compensated split is

D06 Issue #300 / PR #303, original Wilson–Majorana, Renko6626,
native ChatGPT Astra. Parent 20b2d78bf9e0843c18ed8af5b04f44f262546ae2;
input main 75505b985dff51c164909d695e35051282bc64b1.
Use actual [R178](e14_covariant_hodge178.md) and
[R179](hodge_lie_residual179.md), not a continuum or Abelian model.
This is a bounded geometry/selection result with exact weak-field
bookkeeping, not a mixed angular norm.

## 1. Exact ordered adjacent-transposition defect

Fix three distinct positive axes \(i,j,k\) and the same root \(x\). Write
\(A=(a,b,c)=(B_{ij},T_jB_{ik},B_{jk})\) and
\(A'=(d,e,f)=(T_iB_{jk},B_{ik},T_kB_{ij})\) for the two ordered
triples of actual based anti-Hermitian plaquette coefficients.
Then \(E=d+e+f-a-b-c=(d_2B)_{ijk}\). Set \(E_{\rm br}^{ord}\)
to the R179 ordered quadratic Lie expression
\(2\sum_{r<s}([A_r,A_s]-[A'_r,A'_s])\) evaluated with the supplied
ordered axes, without silently imposing antisymmetry.
At the **same root**, swapping the first two axes gives
\((-a,d,e)\), \((b,c,-f)\); swapping the last two gives
\((e,f,-c)\), \((-d,a,b)\).
Bilinearity and antisymmetry of the quaternion commutator give
\[
 \begin{split}
 E_{\rm br}^{ord}(j,i,k)+E_{\rm br}^{ord}(i,j,k)&=-2[a-f,E],\\
 E_{\rm br}^{ord}(i,k,j)+E_{\rm br}^{ord}(i,j,k)&=-2[d-c,E].
 \end{split}                                                       \tag{1}
\]
For instance in the last-two swap the sum of the two ordered
commutator differences without the factor 2 is
\([d-c,a+b-e-f]=-[d-c,E]\).
Both defects are at least cubic in real face chords: by the
actual ordered cube identity in R178, \(E\) itself is a local
sum of products of at least two chords. The terms use the true
transported faces; no smoothness assumption is needed.

The \(C_{\rm br}B\) part of the R179 split is different:
it is the direct reindexing of
\(\sum_{ij}\varepsilon_j\iota_i\,[4\,\operatorname{ad}(T_i^*B_{ij})
  T_i^*T_j]B\) (exterior creation/contraction on the indicated forms).
It is equivariant under permutations of positive spatial axes:
the exterior indices and both transports are conjugated together
and the all-index sum has no sorted-triple convention. Thus the
observed cube failure affects \(W_{\rm br}^{ord}=d_2^*E_{\rm br}^{ord}-
C_{\rm br}B\) through the first term, not through a change of output
link index. In \(d_2^*\) the originally stored increasing-triple
entries are extended by exterior antisymmetry. Evaluating the
raw formula on a physically relabeled field requires comparing
a *different* literal order with this extension.

## 2. Exact nonzero witness for the actual raw \(W_{\rm br}\)

Use periods at least four, replicate in \(x_3\), and set all links
to identity except \(U_j(o)=(3+4a_j)/5\), \(j=0,1,2\), with
\(a_0,a_1,a_2=i,j,k\) quaternion units and \(U_3=I\).
For the spatial swap of axes 1 and 2 in the cube \((0,1,2)\),
the actual ordered rooted calculation gives the following table
(in imaginary quaternion coordinates, divided by \(10^4\)):
\[
\begin{array}{c|r|r|r}
x & E^{ord}_{\rm br}(012)&E^{ord}_{\rm br}(021)&\text{sum}\\ \hline
o &(1344,1600,-192)&(192,-1344,-1600)&(1536,256,-1792)\\
o-e_0&(-960,-1280,0)&(960,0,-1280)&(0,-1280,-1280).
\end{array}
\]
At \(o-e_0\) the first positive hop reaches \(o\): the appropriate
based lower faces carry \(+j/5,+k/5\), not negatives. For the swapped
raw field pulled back to the original exterior component, the
difference at cube \(012\) is **minus** the rightmost column.
In \(d_2^*\) on component \(12\) at \(o\) the \(0\)-direction
contribution is lower-minus-upper with \(T_0^*\) from the actual
identity link \(U_0(o-e_0)\). The \(3\)-direction gives zero
since all faces involving it are trivial and the field is
replicated. By the exact equivariance of \(C_{\rm br}\),
\[
 \delta W_{\rm br,12}^{ord}(o)
                 ={(1536,1536,-512)\over10^4}\ne0.                 \tag{2}
\]
Both identity signs and the inverse oriented path are included in
the finite quaternion checker. One can also scale the input
toward identity using the rational chart; the defect then has
the pointwise cubic bound from (1). Equation (2) is a nonidentity
of the **actual** raw coefficient, not a claim that the selected
physical signed angular pairing remains nonzero.

## 3. Compensated split and one exact projected spectral selection

At the same rooted site set
\[
 E_{\rm br}^{sym}(i,j,k)=\tfrac16\sum_{\pi\in S_3}
       \operatorname{sgn}(\pi)E_{\rm br}^{ord}(\pi(i,j,k)).
\]
By the exact cube identity in each orientation,
\(E-E_{\rm br}^{sym}\) is local cubic, and the difference from the
original stored term is cubic. Replace the bracket part by
\(W_{\rm br}^{sym}=d_2^*E_{\rm br}^{sym}-C_{\rm br}B\), and transfer
the exact opposite difference to \(W_3\); the total \(W_2\)
is unchanged. \(d_2^*\) shifts and parallel transports all
factors together, so the same local product bound applies after
transport. Finite incidence gives an \(\ell^2\) correction norm
bounded by \(C(\sum_p \|Q_p-I\|^6)^{1/2}\) just as in R179.
This is an exact redistributed expansion. The correction cannot
be discarded at the \(\beta^4\)-normalized \(H^3\) scale by order
counting alone: its velocity is cubic in chords, the force
contributes one, and each scalar reader contributes two.
The signed fixed-width estimates then only yield \(O(\beta^{-4})\)
for the raw \(H^3\) cumulant difference and its subtracted
\((8/\beta)\) contacts, not little-o. For the contacts the
derivative of the closed adjoint word inserts the cubic
velocity and the real remaining trace supplies one chord, as
in R181. This does not assert any coefficient at that order
is nonzero for the two-reader limit.

This re-split gives a genuine alternative finite-read selected
channel. Keep time fixed and use the one positive spatial swap
\(1\leftrightarrow2\). On the original spatially periodic
physical transfer this symmetry acts unitarily on the physical
Hilbert space and commutes with \(T\). A spin representative
is \(i\gamma_5\gamma_n\), \(n=(e_1-e_2)/\sqrt2\), which commutes
with \(\gamma_0\), preserves \(C\), and implements the spatial
swap on Wilson hoppings. It preserves the canonical temporal
Fock projectors, spatial gauge action and electric convolution,
and conjugates the same Gauss projection. The AP seam is
unchanged. In the symmetric split the two spatial displacement
rows with the same temporal output \(\mu=0\) transform into each
other, for fixed polynomial gauge \(R_M\) and swap-even profile.
Their difference is exactly swap odd. If the actual scalar
reader words are swap-even individually (for example at swap
fixed sites after a scalar orbit average), and both 2+1 groups
are compatible with the spatial permutation, the original
contact-subtracted mixed covariances in this **contrast**
have zero block trace for every pair of transfer eigenvalues:
conjugate both projectors and the two insertion operators by
the unitary, picking one minus sign. Both original gauge
contacts obey the same symmetry since the differentiated
scalar word is odd. Genuine overlap observables also vanish
under the same conjugation. The argument imposes no pointwise
Pfaffian positivity. Alternatively one can form the contrast
of a raw emitter and its **actual** conjugate, without asserting
that it equals a bare difference of raw relabeled rows.

This result does not eliminate the invariant part of the emitter
or a matched angular test with the same nontrivial representation.
For example in the even-fermion, zero spatial momentum sector,
the proper three-cycle \(C\) and a proper signed spatial
permutation \(S\) (negative of a transposition on all three
coordinates) obey \(SCS^{-1}=C^{-1}\) on this even sector.
Translation sums of the three spatial plaquette characters
times the invariant Fock vacuum provide nonzero cyclic
characters \(\omega,\omega^2\): the three orientation sums
are orthogonal by a unique Haar link, and the cycle permutes
them. The physical \(T\) commutes with both spatial lifts, so
these two actual sector spectra are unitarily identical,
including equal-energy possibilities for a matched charged
insertion. This statement concerns sectors, not nonzero
matrix elements of the selected \(D_\beta/J_\beta\) source.
Signed negative-axis permutations are used here only for
the canonical **transfer** degeneracy, not as a proven
equivariance of the anchored Hodge split. No bound on the
original mixed low band or a D06 acceptance change follows.
