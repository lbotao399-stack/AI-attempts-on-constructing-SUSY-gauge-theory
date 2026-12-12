# Recursive open-slab stitching gives a surface-order sampling exponent

Draft analytic complexity bound for an exact sector-covering positive-mass sampler, not a sampling run or a positive original-gate certificate. The parent even cyclic slab and polynomial interface notes are inputs. Here the recursion uses the original collar's nonnegative convolution root, not only positive type.

## Open-axis interface for arbitrary splitting multiplicity

On a rectangular parent whose split axis is already open, partition into \(r\ge2\) identical children along that axis. Only between-child crossing plaquettes are missing from the product child law. After the fixed Wilson normalization write the actual plaquette weight \(W=e^{-\beta e}w\), \(w=f*f\), with the original smooth real nonnegative central inversion-symmetric \(f\). The Wilson energy is bounded on the group, so on every crossing plaquette \(W\ge e^{-C\beta}w\). Use this only in a lower bound for the stitched partition; the acceptance procedure itself restores \(W\), not \(w\).

On the graph of tangential face links let \(P\) be the Haar vertex-gauge projection and let \(T_f\) be tensor central convolution by \(f\) on the face links. The operator \(B=T_fP=PT_f\) is self-adjoint with a pointwise nonnegative kernel; it need not be positive semidefinite. The crossing-link integration with \(w\) is exactly \(B^2=T_wP\), by convolution and \(P^2=P\). If \(b=(\int f)^{\#\mathrm{face\,links}}>0\), then \(B1=b\,1\). The repeated child face kernel \(A\) is bounded, symmetric by spatial reflection (or open temporal reflection with the AP seam placed on the first periodic cut), and pointwise nonnegative. These symmetries retain the same odd Wilson polynomial, including on ungapped principal children. Faces are distinct, so child width is taken at least two.

Set \(S=BAB\). Unlike an abstract positive square root of the crossing kernel, this choice makes \(S\) pointwise nonnegative and symmetric. With \(Z_c=\langle1,A1\rangle\), the open-chain integral with \(w\) is
\[
 \langle1,A(B^2 A)^{r-1}1\rangle=b^{-2}\langle1,S^r1\rangle
       \ge b^{2(r-1)} Z_c^r .
\]
For the inequality, any nonnegative symmetric bounded kernel \(S\) on a probability space with \(a(x)=\int S(x,y)\,dy\), \(z=\int a>0\), gives the reversible Markov kernel \(S(x,y)/a(x)\) on \(a>0\) with stationary density \(a/z\). The open path integral is \(z\,\mathbb{E}\prod_{j=1}^{r-1}a(X_j)\). Jensen and \(\int(a/z)\log(a/z)\ge0\) give at least \(z^r\). Zero rows have no stationary weight, and the entropy argument can use a limit if needed. Here \(z=b^2 Z_c\). The proof works for odd \(r\); there is no cyclic odd-trace claim.

Replacing the lower comparison \(w\) by the actual \(W\) costs at most \(C\beta\) in log weight per crossing plaquette. Use the actual \(W\) also in the upper rejection envelope. Thus the gauge contribution to the log of inverse acceptance is bounded by \(C(1+\beta)\) times the interface area, with fixed factors from \(b\) and bounded normalization. This argument works with open tangential face boundaries as well.

## Recursive positive-mass sampler

Use a common polynomial degree \(O(\log N)\) throughout at the physical \(m\) that is a positive inverse power of the original \(N\), and use the original \(\beta\asymp\log N\) throughout. The parent and children polynomial actions differ by rank \(O(k\,\mathrm{area})\) in the fermion matrix and have the same massive singular floor, even if none of the principal Wilson blocks is gapped. The finite-rank log modulus comparison therefore costs \(O(\mathrm{area}\log^2 N)\) per split. At the top only, passing from the full polynomial approximation to the actual gapped original sign costs \(O(1)\) in log modulus by the chosen degree. No local gap assumption on children and no sector-mixing hypothesis enter.

For the periodic first cut in each of the four axes use two identical children and the even cyclic trace lower bound. For time, put the AP link seam on one of these omitted cut planes; the child reflection then has no internal seam in the split direction. Along a different split axis the seam is tangential and is preserved by reflection. Once an axis is open, use the open-chain bound above, with three equal children per split if desired. Haar crossing variables and normalized independent child draws, followed by rejection restoring all omitted weights, generate the exact normalized parent distribution. Iterating through the hierarchy restores the exact original positive-mass law with all sectors.

For the repository sequence \(N=32\cdot3^j\), first make a binary cut in each axis, then repeatedly make three subdivisions along each open axis, reducing all four side lengths by a factor three per complete round. Stop at a fixed minimum side at least two; the leaf volumes are bounded independent of \(N\). Along every ancestral chain the interface areas sum to \(O(N^3)\), by geometric decrease per round; each split has bounded multiplicity. The recursive expected number of elementary leaf proposals obeys a bound from the product of inverse acceptance envelopes along a maximal ancestral path, times the number of leaves. Leaf Haar rejection has only polynomial cost in \(N\) using the fixed-volume massive floor and an identity ball of radius \(c/\sqrt\beta\). Consequently the proven total proposal-count upper bound is
\[
 \exp[O(N^3\log^2 N)]
\]
on this sequence. It is still impractical at macroscopic cutoff; the result identifies a surface rather than volume complexity exponent for this exact oracle. It does not imply a usable native numerical error bound at the main cutoff, a massless rejection sampler, or a uniform positive ratio/source bound.
