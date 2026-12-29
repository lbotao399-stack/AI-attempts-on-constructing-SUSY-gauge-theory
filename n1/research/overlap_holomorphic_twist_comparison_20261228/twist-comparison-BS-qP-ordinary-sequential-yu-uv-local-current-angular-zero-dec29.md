# Exact zero of the ordinary local-current sequential (yu,uv) arm on the punctured radial domain

This is one further genuine computed contribution in the high qP ordinary selected scalar. It applies after decomposing the CURRENT LINEAR spectator gauge response into the exact local term -4s f γX and the longitudinal Ward term, as independently reviewed. It is not an assertion that the entire original diagram can be set to zero before the full longitudinal/source forest restoration. The remaining point-supported P-local proper response must still be handled in the same fixed scheme.

## 1. The surviving ordinary topology and exact contact-current replacement

Fix x=current shell, y=P root=0, type-I gauge lines x-u and y-v, spin lines y-u and u-v. The current spin is unvaried, one P spin hard at u, the other spin slot of u goes to v; v emits the remaining soft spin. This is the previously enumerated (yu,uv) triangle with attached current root. There is no intervening u-v gauge line. Treat the current gauge line using its exact Maxwell spectator identity. Its local piece is B_\nu^A(u)=-4s f(u)(γ_\nu X_A(u))_1, with A the current spectator color; the full longitudinal piece ∂H remains separately accounted in the complete background Ward response.

The mixed line from P curvature f^D(y) to spin end X_i^C(u), emitted spin d at v, is exactly the prior usual curvature-spin line. Strip g/(8π²), color ε_{d D C}, and keep the full differentiated logarithmic harmonic moment:
 M_i(u)=Σ_ρ [γ^ρ γ_m ∂_{y,n}-γ^ρ γ_n ∂_{y,m}]_{i,j}
                          ∂_{u,ρ} D_y^{curv}(P_k log |u-y|²).
Here use emitted soft spin j and physical symmetric external jet P_k; the remaining P curvature derivative list appears literally. As in the square calculation the same compatible Weyl gamma contraction kills any finite polynomial/undifferentiated-log term when all derivatives hit the external polynomial. The checker asserts no log in each individual nonzero mixed line. This removes the IR constant for THIS mixed curvature line, unlike the non-curled nonlinear-current arm.

The outer soft-spin response of hard P spin X_β^B(y) to raw gauge field a_ν^A(u) and external spin X_i^C(u) is
 -(g/2) ε_{C A B} [γ^ρ γ_ν]_{βi} ∂_{y,ρ} G0(y-u).
This is exactly the reviewed raw mixed covariance divided by the raw gauge propagator factor4, i.e. the canonical first weak Dirac response in raw a units; not an extra Majorana factor. Insert M_i(u) for its soft X and B_\nu^A(u) for its gauge. In the fixed order of current then P spins, both minus spin replacement signs multiply plus before the local-current sign. Explicitly for first P hard slot, contracting it with the appropriate u spin crosses two odd entries, and contracting other u spin with v hard crosses the emitted v spin once; restoring emitted spin to the first P slot crosses its spectator once, giving plus. For second P hard slot the two contraction crossings both odd and the restored position unchanged, also plus. Equivalently use the two sequential ordinary first-weak response operators with their established signs and fixed order. Color factor ε_{C A B} ε_{d D C} times the original P epsilon and the graded output permutation gives exactly -1 after summing B,C,D for each of the allowed twelve allocations. One should not insert an extra loop automorphism or pair factor; the original two labeled vertex assignments already cancel the expansion 1/2!.

The numerical common prefactor before output conversion is s g²/(16π⁴) with the free outer G0 stripped 1/(4π²), mixed stripped g/(8π²), local B -4s and outer response −g/2. Including sphere area2π² and original same P/output/current normalization factor -1/(32s) gives -g²/(256π²). It multiplies the angular coefficient below and the radial f(r)dr/r integral. No arbitrary current scale or new source fit is used.

## 2. Exact pairwise angular cancellation

Selected output is again c2^0 c22^1 c111^2 (ordinary raw X_-^0, D_m X_-^1, D_n²X_+^2). The unvaried P spectator is fixed at y, the remaining two color/jet allocations are emitted d at v and current spectator A (evaluated at u through B_\nu). Use the exact same seven P polynomial terms, twelve allocation table, null directions n,m and normalized external jets as in the square benchmark. Current spectator polynomial is evaluated at u, not x, after the local Maxwell replacement. Outer derivative of the free inverse radius R^-1 at y=0 includes every actual hard P spin derivative; signs are the y derivatives of u-y. Do not replace these by total derivatives of P. The angular factor is the ordinary S³ average of
 Σ_{ρ,ν,i} [γ^ργ_ν]_{βi} γ_ν[1,sj]
 (∂_{y,ρ} D_y^{hardspin} R^-1) M_i(u) times the current spectator polynomial,
with R=|u-y|² set to1 only after differentiating and y=0. Here sj is current dotted spin. Exact rational Clifford and sphere integration yields for the six P hard/spectator choices, with the two emitted/current allocations per row:
  (4/5,-4/5),
  (4/5,-4/5),
  (4/5,-4/5),
  (4/3,-4/3),
  (8/15,-8/15),
  (8/15,-8/15).
The P coefficients and exact color-order sign are identical between the paired allocations, hence each row cancels. The total angular sum is identically ZERO, not a numerical cancellation inferred from the formal answer.

The homogeneous radial degree is -4 after the local-current replacement: outer spin line r^-3-hard derivative, inner mixed line r^(emitted degree-2-curv derivative), current spectator polynomial r^current degree, with total P derivative2 and output derivative3. Thus radial integral f(r)dr/r would have a proper log UV issue for individual allocations. The angular zero holds for every r>0, before any such integration, so the summed local-current contribution on every punctured radial domain with common radial cut is exactly zero. It does NOT determine a point-supported P local proper Taylor coefficient: a subtraction of separate allocations can create local contact terms, and those must be matched in the complete original canonical forest. No scaleless diagram prescription is used to set those to zero. In particular this proof is a nonlocal ordinary angular zero, not an unconditional renormalized total even of this topology.

## 3. Matching boundary

The complete ordinary current spectator family still includes the longitudinal H terms paired by the graded background Ward, nonlinear current arm (whose isolated radial log coefficient is nonzero), the other type-I sequential (yv,uv) and type-II gauge cubic response, plus the factorized P proper term and all actual source/end/receiver restores. The actual original high physical lattice qP row requires source-specific normalized derivative/path covariance, true grade2 proper forest and physical Gram; nothing in this ordinary zero supplies that automatically. No total ordinary qP cancellation or physical Q2 claim. This computed zero is an additional mechanism independent of the formal target Q1P=0.

Companion check_twist_comparison_BS_qP_ordinary_sequential_local_current_arm_dec29.py, exact SymPy rational Clifford, color and sphere moments; prints twelve allocations and asserts total zero.
