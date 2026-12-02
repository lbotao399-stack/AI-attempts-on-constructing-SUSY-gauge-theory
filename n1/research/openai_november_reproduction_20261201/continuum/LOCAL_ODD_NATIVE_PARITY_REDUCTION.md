# Local odd AP weight is an exterior reduced parity overlap

This is a finite-dimensional-local reformulation in the original
Wilson–Majorana canonical physical Hilbert space. It exhausts the
bounded gauge-invariant algebra of a single site's canonical fermions.
It does not assume that a three-color scalar covariant Laplacian mode
can carry the odd weight.

The local complex creation space has six components, namely color
spin \(1\) tensored with the two canonical spatial spin components.
The local Fock space is their exterior algebra. Grouping by color \(j\),
let \(M_j^+\) and \(M_j^-\) be the even and odd multiplicity spaces
(the color irreducible factor is omitted). The decomposition into
spatial spins is
\[
\begin{array}{c|c|c|c}
 j&M_j^+&M_j^-&(\dim M_j^+,\dim M_j^-)\\ \hline
 0&4\cdot0&3/2&(4,4)\\
 1&2\cdot1&3\cdot(1/2)&(6,6)\\
 2&2\cdot0&1/2&(2,2).
\end{array}
\]
For example the second exterior power is
\((1,1)\oplus(2,0)\oplus(0,0)\) in (color, spin) notation.
The third is
\((2,1/2)\oplus(1,1/2)\oplus(0,3/2)\).
These follow either by elementary character multiplication or the
two exterior Cauchy partitions for degree three. The other degrees
follow by duality and the trivial determinant in degree six.
At zero spatial momentum, the color \(j=2\) channel in particular
gives spin-\(1/2\) (cubic double-group \(G_1\)) local odd matrix units.
This is different from the color-singlet vacuum-to-triple spatial
spin-\(3/2\) sector. It does not imply that the physical \(G_1\)
channel propagates.

After all exterior Gauss constraints, the remaining local color
constraint gives an orthogonal Hilbert decomposition
\[
 \mathcal H_{\rm phys}
   =\bigoplus_j (M_j^+\oplus M_j^-)\otimes E_j .
\]
Here \(E_j\) is the exterior conjugate-color multiplicity obtained
by coupling to the unique normalized local color singlet. No
finite-dimensional restriction is placed on \(E_j\), and the
native transfer can mix these local sectors. A local color-scalar
odd matrix unit is
\(A_{j,ab}=|a,+\rangle\langle b,-|\otimes I_{E_j}\)
on its summand, zero elsewhere. The 56 such units and their
adjoints span all local color-invariant odd canonical marks.

Let \(T\) be the original positive Gauss/AP transfer,
\(Z=\operatorname{Tr}T^N\), and \(R_j^\pm(t)\) the partial trace
over \(M_j^\pm\) of the corresponding diagonal block of \(T^t\).
For \(0<u<N\), exact contraction of the odd units gives
\[
 \frac{1}{Z}\sum_{j,a,b}
 \operatorname{Tr}\big(
    T^{N-u}A_{j,ab}T^u A_{j,ab}^\dagger+
    T^{N-u}A_{j,ab}^\dagger T^u A_{j,ab}
 \big)
 =\frac1Z\sum_j\operatorname{Tr}_{E_j}
       \big(R_j^+(N-u)R_j^-(u)+R_j^-(N-u)R_j^+(u)\big).
\]
This is an equality in the original signed normalization and
does not discard either orientation. Substituting the self-adjoint
real and imaginary units with factor \(1/\sqrt2\) gives the same
sum of genuine self-adjoint positive reflected diagonals.
The derivation uses only the matrix units' local action;
inserting projections that commute with the transfer is not needed.

For even \(N\), put \(Y=T^{N/2}\), take the midpoint, and let
\[
 \mathcal S=\sum_{j,p=\pm}\|R_j^p(N/2)\|_2^2,\qquad
 \mathcal D=\sum_j\|R_j^+(N/2)-R_j^-(N/2)\|_2^2
\]
in Hilbert–Schmidt norm on \(E_j\). The total midpoint weight
is exactly \((\mathcal S-\mathcal D)/Z\).
The denominator \(\mathcal S\) is comparable to \(Z\) even
without any physical parity-balance assumption:
\[
 Z/24\le \mathcal S\le 6Z .
\]
To see the lower bound, pinch \(Y\) over the 24 local
\((j,p,a)\) blocks. Positivity implies
\(\|Y_{ij}\|_2^2\le\|Y_{ii}\|_2\|Y_{jj}\|_2\) by the positive
two-block factorization through a contraction and Schatten Hölder.
Hence \(\operatorname{Tr}Y^2\le24\sum_i\|Y_{ii}\|_2^2\).
Each \(R_j^p=\sum_aY_{(j,p,a),(j,p,a)}\) is a sum of positive
operators, so its squared norm dominates the sum of their squared
norms. Conversely Cauchy–Schwarz gives an upper with the largest
multiplicity \(6\), and the sum of diagonal norms is at most
\(\operatorname{Tr}Y^2\). Infinite-dimensional exterior spaces
follow by finite subspace compression and monotone/trace limits.

Thus a relative midpoint reduction
\(1-\mathcal D/\mathcal S\gtrsim N^{-q}\) is equivalent, up to
fixed constants, to midpoint weight of this order in the finite
frame. The total trace parity partition alone cannot establish it:
two reduced positive operators with equal traces can have disjoint
supports. A polynomial lower would identify some local mark useful
for a continuum renormalization; upper estimates and limiting
OS consistency would still be necessary. Neither a signed reduced
parity overlap lower nor X3 is established here.

For each self-adjoint mark the genuine AP diagonal is log-convex in
\(u\) and symmetric under \(u\mapsto N-u\), as the two spectral
thermal orientations show, so its midpoint is its minimum. An
even-\(N\) midpoint lower applies at the original separated lag
\(N/3\) along \(6\mid N\); using real powers yields the midpoint
identity also for odd \(N\) as a spectral comparison. No fractional
time insertion is assumed in the regulator.

A global-parity limitation persists even with the local singlet
Fock space above. As a finite structural reference, keep the
single-site color \(j=0\) space, with one even state at occupations
\(0,2,4,6\) and four odd states at occupation \(3\). Let the
independent-site transfer be
\(\bigotimes_x \exp(-h_N n_x)\), \(h_N=c\log N/(3N)\), \(0<c<3\).
Putting \(x=N^{-c/3}\), the ratio of parity-twisted to ordinary
full AP partition equals
\[
 \left(\frac{1+x^2+x^4+x^6-4x^3}
                   {1+x^2+x^4+x^6+4x^3}\right)^{N^3}\to0 .
\]
Nevertheless at this origin every bounded single-site odd mark
has interior AP diagonal \(O(\exp(-\delta Nh_N))\), by its
fixed eight-dimensional matrix and a minimum occupation
difference one across opposite parities; other-sites factors
cancel. Thus global parity balance does not force a constant
local overlap. This is a finite local-product example, not a
counterexample to polynomially renormalized odd survival or
the interacting Wilson trace.

There is also a direct local spin-\(1/2\) odd mark using the actual
Gauss-law puncture charge. With canonical annihilators \(c_{a,s}\)
and \(\rho^a=-i\sum_{b,c,s}\epsilon_{abc}c_{b,s}^\dagger c_{c,s}\),
put \(O_s=\sum_a c_{a,s}\rho^a=\sum_a \rho^a c_{a,s}\).
The equality follows because the contracted adjoint commutator
vanishes. It is gauge invariant and transforms as the canonical
spatial spinor. It vanishes on the local color-singlet sector
and is nonzero, for example
\(O_\uparrow c_{1,\uparrow}^\dagger c_{2,\uparrow}^\dagger|0\rangle
=2i c_{3,\uparrow}^\dagger|0\rangle\).
On the actual Gauss physical vectors, in convention
\(\rho^a+G_{\rm el}^a=0\), the same mark equals
\(-\sum_a c_{a,s}G_{\rm el}^a\) on the common core; the gauge-only
derivative commutes with the canonical \(c\)'s.
This tests the local \(G_1\) channel through puncture electric
color, not through scalar adjoint diffusion. No relative
energy or propagation estimate follows from this Gauss identity.

The charge mark has a sharper exact contact:
\[
 \sum_s\{O_s,O_s^\dagger\}=3\sum_a(\rho^a)^2 .
\]
Indeed, for fixed \(s\), commuting \(\rho_a\) through the CAR
in \(\sum_{a,b}\{c_{a,s}\rho_a,\rho_b c_{b,s}^\dagger\}\)
gives \(\rho^2+\rho_s\cdot\rho\), where \(\rho_s\) is the
contribution of that spin row to \(\rho\). One may see the
second term directly from
\(i\sum_{a,b,d}\epsilon_{abd}c_{b,s}^\dagger c_{a,s}\rho_d\).
The remaining terms either give \(\rho^2\) by the CAR delta or
cancel by the adjoint charge commutators. Summing two spin rows
and \(\rho_\uparrow+\rho_\downarrow=\rho\) gives the formula.
The companion exact full six-mode CAR check also verifies it
as a \(64\)-state operator identity.
Its native AP expectation is \(3\omega(\rho^2)\), equivalently
\(3\omega(\sum_a(G_{\rm el}^a)^2)\) in the Gauss quadratic form.
The contact has values \(0,6,18\) in the local charge
\(j=0,1,2\) blocks. The [physical charge law](../majorana_elimination/local_gauss_charge_spectrum.md) determines its limiting expectation. The [two spinor orientations](../majorana_elimination/local_charge_spinor_spectrum.md) give the separated diagonal at fixed clock and its exponential rate at a fixed fraction of the period.
