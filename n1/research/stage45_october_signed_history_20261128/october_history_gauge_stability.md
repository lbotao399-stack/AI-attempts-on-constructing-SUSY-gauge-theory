# Tagwise relative gauge stability for a fixed October history

Fix the depth \(k\ge2\) before the volume and the coupling, with ratio three at each step. Use the exact October normalized kernels and their original site/bond tags at all levels \(0,\ldots,k-1\). The terminal gauge \(U_k=V\) is fixed. The positive coefficients of the bare fine Wilson plaquette action and each kernel penalty can be any fixed values, after factoring a common \(g^{-2}\) out of the gauge exponent. Assume the original branch conditions. On a fixed sufficiently small intrinsic-curvature domain for \(V\), this proves a coherent-history stationary field and a uniform quadratic lower bound for the relative gauge exponent, **for every complete set of prediction tags**. No intermediate gauge field is set to its staircase in the integral. This gauge-side argument uses no fermion positivity or determinant.

## 1. Exact history and coherent reference

The unnormalized gauge density is
\[
 e^{-\beta_0\mathcal S(U_0)}\prod_{j=0}^{k-1} K_{O,j}(U_j,U_{j+1}),\qquad
 \mathcal S(U_0)=\sum_p \operatorname{price}(U_{0,p}) .
\]
Here \(\beta_0 g^2\) and all \(\beta_j\kappa_j g^2\) are fixed positive constants. The full tag expression in each \(K_{O,j}\) is the one in the [identity-coarse proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/17bdd6e2b113a596c493668c7cc1841801e9cc65/n1/research/stage45_thermal_gap_followup_20261128/october_identity_covariance.md). In particular its penalty normalizer is independent of the prediction and is retained exactly.

Fix successive intra-cell forests from the coarsest integrated level down to the finest. At each step fix the gauges at the next level's roots and propagate the site frame constantly into each finer subcell before fixing the next forest. The finer transformations in turn are identity on their retained roots. All changes of variables are successive left/right Haar translations of compact links. They leave independent normalized orbit Haar variables and the product Haar coordinates for nonforest links. The predicted transport between roots transforms with the two retained endpoint frames because both the anchored minimizing frame and the adjusted axial frame transform by their original path covariance. Tag weights are unchanged. Thus the fixed terminal links and the complete tagged scalar kernel are unchanged by the nested forest change. Any fermionic sources later used in this coordinate change are transported at their original endpoint frames and must retain the orbit variables.

Use the same aligned centered three-cells as the fermion operator. Write \(E_j(V)\) for the coherent staircase into the level \(j\) links. Its cells have side \(3^{k-j}\) in level \(j\) units. An internal link is identity and every crossing link is the corresponding terminal link. All nested forest links are identity. The straight three-link transporter \(T_j(E_j(V))\) is exactly \(E_{j+1}(V)\). Every staircase plaquette is identity or one terminal plaquette. Write \(U_j=E_j(V)\exp(iu_j\cdot\sigma/2)\) on the corresponding principal Haar domains \(|u_{j,e}|\le2\pi\). The integrated angles and tags can be grouped in terminal cells. At fixed depth there are finitely many per cell, independent of volume. For a real candidate center \(v\) write \(U^0_j=E_j(V)\exp(iv_j\cdot\sigma/2)\), \(w=u-v\), and \(D=\delta+\|v\|_\infty\) with \(\delta=\max_p d(V_p,I)\).

We use the full history on the cover for bounded-length comparisons. Each local patch of all levels projects into a fixed bounded box of terminal cells. Flatten the terminal links on coordinate-ordered paths in that box and extend that frame constantly through each cell and to all scales. The staircase links then differ from identity by \(O(\delta)\) in that box, by the coarse word filling. Integer offsets are retained through all comparisons before projection to periodic edges. Their counts and incidence bounds at depth \(k\) are finite and independent of volume. This is a local flattening only and permits arbitrary retained holonomies.

## 2. Relative defect propagation for all tags

Use normalized Hilbert–Schmidt matrix norms, equal to the chord norm on differences of \(SU(2)\) matrices. Write \(F_j\) for the complete plaquette array of \(U_j\), and
\[
 X_j(e)=U_{j+1,e}-Q_j^{\rm g}(U_j;t_j,e),\qquad
 Y_j(e)=U_{j+1,e}-T_j(U_j)_e .
\]
At the small center \(v\), \(Q_j^{\rm g}(U_j^0)\) is the unique smooth best prediction, independent of the tags. Use \(\Delta\) for a difference to this center and \(s_j=\|\Delta F_j\|_2,\ x_j=\|\Delta X_j\|_2,\ w_j=\|u_j-v_j\|_2\), summing all actual links at that scale. There is no terminal variation, so \(w_k=0\). Compact chords to the small \(v_j\) are equivalent to \(|u_{j,l}-v_{j,l}|\) on the entire principal domains by the argument in the [relative word-fill proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/705cce231f082a0d9633839285ffb7b9cab2211a/n1/research/stage45_october_stationary_20261128/october_stationary_covariance.md).

Every baseline face, \(X_j^0\), and \(Y_j^0\) is \(O(D)\) on a fixed support. Apply the relative predictor estimate (2) of that proof separately at scale \(j\), keeping all its original tags and finite supports. It gives
\[
 \|\Delta Y_j\|_2
 \le x_j+C_k(s_j+D w_j).                                    \tag{1}
\]
The estimate applies to the difference of actual unitary matrices in their common endpoint frame. A branch outside the local smooth neighborhood is included using the absolute predictor estimate, whose baseline \(O(D)\) cost is paid by the nonzero threshold on that support.

For the next plaquette, compare the word on \(U_{j+1}\) with the word on \(T_j(U_j)\). Insert their difference \(Y_j\) one link occurrence at a time. Subtract the same telescoping expression at \(U^0\). Varying its inserted difference costs \(\Delta Y_j\). Varying a surrounding factor costs the local coordinate difference at either level, multiplied by \(Y_j^0=O(D)\). An inverse occurrence uses \(A^{-1}-B^{-1}=-A^{-1}(A-B)B^{-1}\), with the same relative estimate. The thin plaquette itself is a rectangular length-three-by-three loop in level \(j\) links. Its relative difference is bounded by \(\Delta F_j\) and by \(D\) times the local coordinate differences, by (1) of the relative word-fill proof. Bounded incidences then give
\[
 s_{j+1}\le C_k\bigl(s_j+x_j+D(w_j+w_{j+1})\bigr).           \tag{2}
\]
The relative estimate pays all occurrences in the two-scale supports. It does not apply an inequality for an independently assigned coarse face.

For a level \(j\) link contained in one of its own side-three cells, the root–link–root path in the actual forest gauge is that link; its relative difference is bounded by the local relative word fill. A crossing link can be compared to \(T_j(U_j)_e\) for its coarse crossing. The word for their difference, after multiplying by the inverse thin transport, is a bounded closed fine loop in the two adjacent cells. Its relative estimate has the same face and \(D w_j\) terms. Finally \(\Delta T_j=\Delta U_{j+1}-\Delta Y_j\). The number of fine crossing links sharing one \(T_j(e)\) is bounded by the fixed block size. Summing and using (1) gives
\[
 w_j\le C_k\bigl(s_j+x_j+w_{j+1}+D w_j\bigr).                \tag{3}
\]
First iterate (2) forward from \(s_0\), then iterate (3) backward from \(w_k=0\). Since the depth is fixed, these are finite linear recursions with constants depending only on the fixed history geometry. For sufficiently small fixed \(D\), absorb the last contribution \(C_kD\|w\|\) to obtain
\[
 \left(\sum_{j<k}w_j^2\right)^{1/2}
       \le C_k\left[s_0+\sum_{j<k} x_j\right].               \tag{4}
\]
Indeed the forward induction gives \(s_j\le C_k(s_0+\sum x+D\sum w)\), and each backward step of (3) adds at most a fixed multiple of that expression; \(\sum w\le\sqrt{k}\|w\|\) is harmless. The reverse inequality with a fixed constant follows from locality and uniform Lipschitz bounds relative to the small \(U^0\). For the predictor use common analyticity on small supports and compactness on supports where \(\|w\|_{\rm local}\) exceeds the fixed branch threshold. All estimates also apply when any prescribed subset of angles is left at its baseline value, by zero extension of \(w\).

## 3. Smooth gauge stationary field and full rough relative energy

Let \(G_{\rm sm}(u)\) be the history gauge energy after factoring the common \(g^{-2}\) and using the actual smooth predictions on the common small neighborhood of the coherent staircase. The local branch neighborhoods are uniform by the simultaneous cover flattening of Section 1 and the finite-patch analytic implicit function argument of the one-level proof. The gauge gradient has \(\|\nabla G_{\rm sm}(0)\|_\infty\le C_k\delta\), since each actual baseline cost defect is \(O(\delta)\). The real Hessian is finite range in terminal-cell coordinates. Dividing (4) by the variation parameter along smooth curves through the staircase and taking the limit bounds \(\|w\|\) by the linearized fine faces and prediction defects. In the Hessian the positive differential squares of these defects have their fixed positive action coefficients. Terms with a second derivative multiply an \(O(\delta)\) baseline defect and cost \(C_k\delta\|w\|^2\) by the finite-patch second derivative and bounded incidence. Thus \(G_{\rm sm}''(0)\) has a uniform positive spectral interval for sufficiently small fixed \(\delta\). Its inverse has bounded row sum by the finite-range inverse argument, and local third derivatives have fixed rooted bounds. The contraction using \(G_{\rm sm}''(0)^{-1}\) then gives a real solution \(\nabla G_{\rm sm}(v)=0\) with \(\|v\|_\infty\le C_k\delta\). No fine Pfaffian is part of this stationarity equation. All actual smooth tags agree at that center.

For any actual tag assignment, \(G_{\rm tag}(u)\) is the fixed positive weighted sum of the squared defects \(F_0-I\) and \(X_j\), with the factor one half from price. For each such defect \(A\), expand its square around \(v\) and subtract its actual smooth linear term:
\[
 \tfrac12\|A(u)\|^2-\tfrac12\|A(v)\|^2
   -\operatorname{Re}\langle A(v),A'_{\rm sm}(v)w\rangle
 =\tfrac12\|\Delta A\|^2+
   \operatorname{Re}\langle A(v),\Delta A-A'_{\rm sm}(v)w\rangle .
\]
The nonlinear bracket on the right is \(O(\|w\|_{\rm local}^2)\) on small supports by analytic Taylor expansion, and on rough supports by boundedness of the exact tagged defect, boundedness of the smooth linear term, and the nonzero threshold for \(\|w\|_{\rm local}\). Its other factor has norm \(O(D)\). Sum with the fixed incidences. At the stationary field the common smooth linear terms cancel, independent of every tag choice. Equation (4) lower bounds the positive squared terms and the compact Lipschitz bound gives the upper estimate. We conclude
\[
 c_k\|w\|^2\le G_{\rm tag}(v+w)-G_{\rm sm}(v)\le C_k\|w\|^2  \tag{5}
\]
for fixed sufficiently small intrinsic terminal curvature, all compact integrated fields, and every actual prediction tag. It applies directly to zero extensions from any subset of the integrated coordinates. No lower bound on individual site/bond weights was used.

At fixed site tags, summing the independent bond tags preserves (5), since their exact product measure has mass one and all tags have the same baseline. The site weights are nonnegative, bounded relative to the independent uniform tag law, and identically one in the common smooth region. The bound after whitening by the positive finite polynomial of \(G_{\rm sm}''(v)\) is therefore exactly the needed scalar bad-block inequality: fixing all outside bad-collar variables to zero leaves the complete original compact domain and the same lower exponent for every surviving inside site-tag assignment. Keep the actual hard Haar factors and all touched site factors as in the [tagged one-copy proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/705cce231f082a0d9633839285ffb7b9cab2211a/n1/research/stage45_october_stationary_20261128/october_tagged_one_copy.md). Counts, degree choices and block dimension depend on \(k\) but not the volume. Equation (5) is a purely gauge estimate and can be used with coefficient-valued fermion decorations, including ones for which the exact multilayer physical Pfaffian is singular or negative.

This is the gauge input for an exact fixed-depth composition. It is not an iteration uniform in \(k\), an assertion of positivity of the unmodified history Majorana matrix, or a physical critical trajectory estimate.
