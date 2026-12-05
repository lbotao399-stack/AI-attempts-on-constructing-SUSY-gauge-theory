# Exact center-surface reduction of the ambient AP one-hole Gram

The finite-cutoff B02 one-hole test has the actual adjoint AP overlap mixed matrix \(A_{-+}\) as its raw Grassmann numerator. Keep the physical Wilson gauge measure, both thermal cut layers and the physical normalization. There is an additional exact reduction of that **ambient** gauge integral: integrate the entire fundamental SU(2) center fiber analytically while retaining adjoint geometry and the Wilson measure.

Choose measurable edge lifts \(u_e\) of \(R_e\in SO(3)\) and let \(U_e=z_eu_e\), \(z_e\in\{\pm1\}\). Normalized SU(2) Haar disintegrates into normalized SO(3) Haar and independent uniform \(z_e\). The adjoint Wilson kernel, \(\operatorname{sgn}(H_W)\), actual AP mixed overlap block, and complete Majorana Pfaffian are functions of \(R\), not \(z\); no locality assumption or approximation is used. The fundamental plaquette half-trace is \(a_p(R)z_{\partial p}\), \(a_p(R)=\tfrac12\operatorname{tr}\prod_{e\in\partial p}u_e^{\pm1}\). Use \(J_p=\beta a_p(R)\) (or the exact coefficient multiplying the half-trace in the action convention), suppressing field-independent Wilson constants.

For a possible center-sensitive test factor, expand it exactly on the finite link-center fibers. Write \(z_C=\prod_{e\in C}z_e\) for a mod-two edge-chain character. For probes whose fermionic holes have \(z\)-dependence, expand each component of the hole as well; multilinearity gives the same formula. The required exact center Fourier weight is
\[
 {\cal W}_{C}(R)=2^{-|E|}\sum_z z_C\,e^{\sum_pJ_p z_{\partial p}}
  =\left(\prod_p\cosh J_p\right)
        \sum_{\Sigma\subset P:\;\partial\Sigma=C}\;\prod_{p\in\Sigma}\tanh J_p .
\]
This is the actual finite-volume physical weight, not a pure SO(3) Wilson action. A change of lifts \(u_e\to b_eu_e\) multiplies the surface sum by \(b_C\); the paired Fourier coefficient transforms by the same character, making the product lift-independent. The \(C=0\) weight is strictly positive by the unsummed representation despite potentially negative individual surface terms. This same \({\cal W}_0\) multiplies the adjoint Majorana Pfaffian in the physical \(Z\), while the one-hole numerator needs no Pfaffian evaluation after exact insertion saturation.

## Gram blocks by spatial mod-two electric flux

For a separately gauge-invariant half probe, invariance under site-center gauge transformations forces any nonzero center character in that probe to be a cycle. A charged adjoint hole does not alter this statement because the site center acts trivially on it. The center factors of a reflected pair \(i,j\) can contribute only if the sum of the reflected negative-half and positive-half cycles bounds in the full torus. In particular the ambient Gram is block diagonal by the three spatial mod-two winding numbers of the separate half cycles. The time support is a genuine half interval, so these cycles cannot wind in time. This remains valid with actual AP fermions because that boundary sign lives in the adjoint Wilson kernel and is independent of fundamental link centers. A nontrivial single spatial winding with a neutral probe vanishes exactly, while matching winding on both sides is not orthogonal by this rule. Contractible cycle characters within one homology block can mix and must not be dropped. The resulting first nontrivial charged test can be formed by multiplying an allowed probe by a spatial fundamental Wilson loop winding once; at a fixed adjoint link field this has a definite center character even when its coefficient vanishes. The construction gives independent necessary sign tests per sector but no sign claim for a sector.

## Each true time cut is a signed three-dimensional Ising sum

Condition on \(R\) and on the center signs of all links **not** crossing either reflection interface. In a legitimate finite time split with distinct cut layers, each time-space plaquette that touches a cut contains exactly two temporal links from that same cut; the two remaining spatial links lie in the neighboring half slices. Plaquettes touching no cut are kept outside the cut sum. There is no plaquette containing temporal links from both cut layers. Hence both cut center sums factor **exactly** as
\[
 Z_{\rm Ising}(J^{(1)})Z_{\rm Ising}(J^{(2)}),\qquad
 Z_{\rm Ising}(J)=2^{-|V_s|}\sum_{\epsilon}
     e^{\sum_{\langle xy\rangle}J_{xy}\epsilon_x\epsilon_y},
\]
where \(J_{xy}=\beta a_p(R)\) times the product of the conditioned spatial center signs. The original numerator matrix and half probes do not depend on cut center signs. The SO(3) cut fields themselves still need the original full correlated integration; this Ising product does not factor the overlap kernel. For any spatial bond multigraph, direct parity projection gives
\[
 Z_{\rm Ising}(J)=\prod_b\cosh J_b
 \sum_{\Gamma:\;\mathrm{deg}_{\Gamma}(x)\ {\rm even\ for\ all}\ x}
     \prod_{b\in\Gamma}\tanh J_b .
\]
For a tree the even-subgraph sum is exactly one. In general the sum depends only on bond magnitudes and signs of cycle products; flipping vertices changes no cycle products and merely relabels variables. Frustration must be retained, and replacing each signed coupling by its absolute value would change the physical measure. This reduction can be applied before proper ambient quadrature, or the all-link surface expansion can be used instead; they are two evaluations of the same integrations, not two multiplicative factors.

An exact integer replay on a periodic \(2\times4\) strip uses products \(a_p+b_p z_{\partial p}\) (the arbitrary positive two-term weights that model the same character algebra), includes two separate cuts and multiple signed plaquette weights. It verifies 208 exact comparisons: exhaustive link-fiber vs surface sums, lift covariance, and independently summed cut vs factorized cut. The genuine winding and matched-winding operators are included. The algebra and selection rules are dimension-independent; this checker does not evaluate the four-dimensional adjoint matrix or native Gram. No finite-cutoff sign, B02 closure, or score change.

## Strict product plaquette collar (exact extension)

If the native cutoff is inserted as an actual plaquette product, keep it in the same center summation. At fixed SO(3) lifts set \(f_p(s)=\exp(\beta a_p s)w_p(s\,u_{\partial p})\) using the original nonnegative fundamental plaquette cutoff at the lifted group element. Write \(A_p=(f_p(+)+f_p(-))/2\), \(B_p=(f_p(+)-f_p(-))/2\). Then the undivided formula is exactly
\[
 {\cal W}_{C}^{\rm collar}=
 \sum_{\partial\Sigma=C}\,
 \prod_{p\notin\Sigma}A_p\prod_{p\in\Sigma}B_p.
\]
It remains defined when either or both signs have zero weight. If the entire frozen fiber weight is zero it contributes zero to the unnormalized numerator and partition; do not condition by it. At a cut the factor is a binary **pair-weight** sum, separate for each cut as above. When all pair weights are strictly positive one may express it as a signed Ising exponential times scalar factors; the product form works without logarithms at hard zeros. The winding selection follows from the same center boundary condition and is unchanged. This extension assumes a product of plaquette weights, not a global indicator coupling both cuts; a collar-restricted application in any case cannot decide the unrestricted gate. Companion hard-zero replay checks another 208 exact comparisons.
