# B02: a surface-exponent lower bound for the neutral sector

Draft estimate under the full original positive-mass law. This is not a cutoff-uniform neutral fraction and does not bound the massless partition ratio: neutral fields can still have soft modes or exact non-topological zeros.

## Exact relative-index separation by inertia

Let \(H_0\) be a uniformly gapped Hermitian finite-range Wilson kernel. Suppose two Hermitian modifications \(V_1,V_2\), of uniformly bounded operator norm, are supported on separated site sets, and the two single modifications \(H_i=H_0+V_i\) are uniformly gapped. Restrict each perturbation to its range and write \(V_i=U_i^\dagger W_i U_i\) with \(U_i\) the range coordinate projection and \(W_i\) invertible there. For a combined \(U,W=\operatorname{diag}(W_1,W_2)\), the two Schur complements of the bordered Hermitian matrix give
\[
 n_-(H_0+U^\dagger WU)-n_-(H_0)
 =n_-(-W^{-1}-UH_0^{-1}U^\dagger)-n_-(-W^{-1}).
\]
Each single diagonal block on the right is invertible: by Woodbury its inverse is \(-W_i+W_i U_i H_i^{-1}U_i^\dagger W_i\), uniformly bounded without any lower bound on nonzero eigenvalues of \(W_i\). The mixed block has norm at most \(Ce^{-cR}\) when the supports are \(R\) apart, by the finite-range gapped resolvent bound with distance weights. For fixed sufficiently large \(R\), turning this mixed block on does not change inertia (and the two-update operator is invertible). Hence relative Wilson-sign indices add exactly; there is no trace-volume factor in this separation requirement.

## Neutral fields in the spatial half-slab proposal

Use the genuine two-half spatial proposal from the slab estimate, treating the second slab as the reflection of an independent first slab; the AP seam is tangential. The two slabs have identical laws including their internal collar and positive polynomial fermion modulus. Label each first slab by a finite boundary-buffer bin in fixed per-link operator metric resolution \(\varepsilon\). Use buffers of fixed width large enough for the inertia-separation bound and a net of size at most \(\exp(C_\varepsilon N^3)\); the bins may be chosen with actual nonempty representatives. Give the independently proposed crossing links the auxiliary event that all are within a fixed ball of radius \(c\varepsilon\) of identity.

If the two half fields are in the same bin, their tangential face links match to \(O(\varepsilon)\) at both reflection seams. The crossing plaquette holonomies are correspondingly uniformly near identity and have a fixed positive rescaled collar; choose \(\varepsilon\) small once. Compare such a field to the aligned one in which all crossing links are identity and both boundary buffers use the bin representative. Only a uniformly small sup-link change is needed. The associated Wilson operator norm change is uniformly small by fixed coordination; a continuous small interpolation cannot close the known gap. This comparison preserves the actual index, even if no positivity of the plaquette weight is inferred on the interpolation.

Use the aligned representative self-glue as \(H_0\). This is reflection invariant and has index zero: the spin transformation of a spatial reflection reverses the sign of the Wilson kernel while preserving the tangential spin seam. Aligned one-sided modifications likewise have a uniform gap because they are uniformly small perturbations of the corresponding originally glued fields having the true collar. Their two interior supports are uniformly separated on both seams. Let the second discrete label of the first half be the exact relative index of its aligned one-sided modification versus the aligned self-glue. The possible labels are integers in a range \(O(V)\). Inertia additivity shows that the two-half index is the difference of the two labels, since the right change is the reflected left change. Thus a collision of both labels guarantees exact neutral index. This labels each half by its own buffer bin and its own interior, not by the randomly matched second half.

For independently proposed identical halves the probability of this double collision is the sum of squared bin-label probabilities, at least the inverse cardinality \(\exp(-C N^3)/(CV+1)\). The independent crossing identity balls cost \(\exp(-C'N^3)\). On these events the actual crossing \(W\) factors are at least \(\exp[-C(1+\beta)N^3]\) after the fixed Wilson normalization. The positive-mass interface envelope gives the true-vs-block Pfaffian ratio bounded below by \(\exp[-C N^3\log^2 N]\) there and bounded above by \(\exp[+C N^3\log^2 N]\) on the whole admitted support. The crossing weights have a fixed pointwise upper bound per crossing plaquette. Applying the lower and upper bounds to numerator and denominator of the exact reweighted law gives, for even spatial length, \(\beta\asymp\log N\) and fixed polynomial positive mass,
\[
 \mu_m(i_{\mathbb H}=0)\ \ge\ \exp[-C N^3\log^2 N].
\]
This lower bound does not need sampling or any mixing theorem. It is a surface-scale bound for a necessary sector, not a lower bound for a spectral void inside that sector, and the estimate does not extend to zero mass by substitution.
