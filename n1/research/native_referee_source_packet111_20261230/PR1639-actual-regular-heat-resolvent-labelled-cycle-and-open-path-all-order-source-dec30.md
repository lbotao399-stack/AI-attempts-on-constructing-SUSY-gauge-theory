# Actual regular heat scalar cycle and excitation open-path source

This is a convergent analytic source within a true uniformly small-link chart, not merely the fixed-order endpoint differences of the preceding mixed-mark note. All matrices belong to the actual hard-two linked Wilson lattice, with literal fine-first link labels and AP convention of #2132. The perturbed links must be in a gauge/chart in which their increments from the chosen regular reference are uniformly small. Small plaquette curvature alone does not assert such a global chart.

Let H_0 be an actual regular linked reference, and V=sum_e V_e the actual Wilson displacement from distinct literal first-link turns. Each V_e is supported on both endpoint components within radius one of e; its absolute entry sum is <=Cδ_e. With δ=max_e δ_e, bounded incidence gives the weighted row and column bounds ||V||_s<=Cδ for any fixed small s. Distinct labels and repeated occurrences remain separate in sums. The same uniform contour G_0=(z-H_0)^(-1) from the mixed-mark proof has ||G_0||_s<=C_G. Choose δ small so q=C C_G δ<1/2. Then
 G(z)=(1-G_0 V)^(-1)G_0=sum_{k>=0}(G_0 V)^k G_0
in the weighted row/column Banach algebra, uniformly on both contours. The spectral projections retain their meaning for actual real regular U; for sufficiently small complex coordinate perturbations the same contours define their holomorphic continuation. No global volume factor occurs in the row/column bound.

## Excitations: exact labelled open paths

For f_+, f_- the piecewise analytic projected thermal functions of the preceding proof,
 f(H)-f(H_0)=sum_{k>=1} sum_{e_1,...,e_k}(2pi i)^-1 int f(z) G_0 V_{e_1} G_0 ... V_{e_k} G_0 dz .
The sum is absolutely convergent in the weighted row/column norm, even with all ordered labels kept: the matrix whose entries are sum_e |V_e(p,q)| has row and column weighted bound <=Cδ, and |G_0| does as well. A path containing k labels pays its actual propagator distances between successive occurrence endpoints; after multiplying each leg by exp(s d), the same geometric bound C e^-u/2 q^k remains. Fixed J and adjoint give actual creation/removal tensors. Each connected marked path has one open origin and final endpoint; row norm bounds are before collapsing numerical coefficients at coincident endpoints.

If a prescribed set of r actual link labels must occur, distinguish one occurrence for each. Summing their positions costs at most k(k-1)...(k-r+1); no additional global volume sum arises. On restricting to a fixed root label, its finite entry l1 norm can be used rather than a row norm, and outer segments use the same weighted row and column bounds. This recovers genuine marked connecting paths and fixed derivative-order bounds by sum k^r q^{k-r}<infinity. No uniform coefficient assertion in growing r is made here.

## Scalar: exact labelled cyclic path with 1/k

For analytic f(z)=z on the positive contour, zero on negative, the extracted scalar is s_u(H)=u Tr f(H). At each finite volume,
 Tr[f(H)-f(H_0)]=sum_{k>=1}(2pi i)^-1 int f(z) Tr[(G_0 V)^k G_0]dz.
Since G_0'(z)=-G_0(z)^2, cyclic trace gives exactly
 d/dz Tr[(G_0 V)^k]=-k Tr[(G_0 V)^k G_0].
Integration by parts on the two separate contours gives
 s_u(H)-s_u(H_0)
 = u sum_{k>=1} 1/k sum_{e_1,...,e_k}
     (2pi i)^-1 int f'(z) Tr[G_0 V_{e_1} ... G_0 V_{e_k}]dz .
The derivative f' is 1 on the positive contour and zero on negative. The cycle is literal; 1/k cancels the k choices of an occurrence designated as first in a rooted majorant. No arbitrary independent Fock ket normalization is inserted. Formula equally applies to Tr|H| with f' equal +1/-1, giving the exact historical alternative scalar.

For a fixed prescribed anchor e, sum the absolute cyclic terms with that label designated at one occurrence. Split the trace immediately adjacent to that V_e and sum its finite entry norm. The rest are ordinary absolute weighted matrix products, bounded by C_G^k (Cδ)^(k-1). The bound for rooted degree k is therefore C u δ_e q^(k-1), with connecting-distance weights retained round the full cycle. Summing degrees gives a finite per-anchor bound C u δ_e, independent of total volume. There is only one physical anchor sum in the extensive scalar. A fixed number of additional prescribed labels is handled by the same distinguished occurrence argument.

When H_0 is the actual identity-color flat AP Wilson operator and the increments arise from exponential adjoint turns exp(A_e), the degree-one Taylor term in the Lie algebra variables vanishes, not necessarily the entire k=1 finite matrix-displacement term. Indeed G_0 and f'(H_0) are spin-site matrices tensored with color identity, whereas the first derivative V'_e contains the traceless real skew adjoint Lie generator. Its trace contraction vanishes orbitwise, including AP transport signs. The k=1 finite displacement has the remaining bound C u ||A_e||² by the exponential remainder. The cycles with k>=2 have rooted total C u δ_e δ/(1-q). Thus the regular scalar has its true rooted quadratic price, with labels, not just an absolute extensive error. For a nonidentity reference no such color-trace cancellation is asserted without an additional winding/holonomy bound.

## Actual analytic chart and source scope

For an analytic local turn parameter A_e in a fixed complex Lie-algebra ball, the displacement coefficients are holomorphic with uniformly bounded fixed jets, and the same weighted Neumann proof holds in a sufficiently small common complex polydisk: at any row only finitely many link labels contribute. Cauchy estimates for any fixed marked derivative order apply to the convergent rooted expansion with all genuine coordinate labels retained. In particular the analytic estimates do not require a volume-dependent perturbation radius. The reference chart must be actual and regular, and arbitrary hard gauge fields or Borel selection transitions are not analytic. For locally regular patches the original source still must supply the genuine reference/padding and exceptional-owner handling.

The result provides both actual unnormalized excitation sources and actual extracted scalar labels in one regular chart. Original GramHeat/GramStep/GramTrajectory must still propagate these complete source labels through the same selected history and use each heat family's own fitted A vacuum; one may not divide the heat scalar out pointwise. This does not claim the all-depth normalized overlap-to-heat comparison or finite overlap reflection positivity. No new native replay.