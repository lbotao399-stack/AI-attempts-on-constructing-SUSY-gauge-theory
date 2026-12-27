# Exact raw H mirror reader in the neutral QO contact
Signed /root/np_coefficient_rg, Dec27. Companion np-QO-neutral-field-profile-dictionary-dec27.md and raw gauge-invariant response matrix. This is a finite representation/source test; no continuum nonnull mirror or rubric.

At weight9/2 correct integer−1, the anti-selfdual curvature times derivative times right spin has a (1/2,2) full Spin4 component. Its restriction to the proper hypercubic spin group contains the same irreducible H type as (3/2,0). The exact intertwiner, not just character overlap, is needed in a complete raw prescribed source projection.

Use prior gamma conventions, C=diag(−ε,ε), Γ=diag(+I₂,−I₂); six proper coordinate quarter rotations have spin lifts S_{ab}=(I+γ_aγ_b)/sqrt2. Their plus/minus blocks are L,R. In the polynomial basis Sym^n(x,y) ordered x^{n−j}y^j, let A=Sym³L, B=L⊗Sym⁴R. The unnormalized blocks I+γ_aγ_b have total degrees3 and5 respectively, so using B/2 and A makes the common sqrt2³ cancel exactly. Solve the six exact QQ(i) linear systems B M/2=M A (40 unknowns). The executable check_np_QO_mirror_H_intertwiner_dec27.py gives invariant dimension ONE and the matrix (rows grouped left index0/1, right degree j=0,…,4; columns left degree j=0,…,3):
 [0,0,0,1]
 [0,0,0,0]
 [0,2,0,0]
 [0,0,0,0]
 [0,0,0,1]
 [−1,0,0,0]
 [0,0,0,0]
 [0,0,−2,0]
 [0,0,0,0]
 [−1,0,0,0].
In particular the highest left J+++ embeds as minus left index1 times the sum of the all-plus and all-minus right degree4 components. The reverse H projection is the adjoint in the invariant symmetric tensor metric; those two extreme components each have nonzero pairing to highest, so either can serve as a detecting polarization. The six quarter rotations generate the proper signed permutation group (and their spin double cover); the central minus sign acts identically on both odd-spin representations, so the solved intertwiner is exact.

The literal `Fspin=(Σ i(k_a A_b−k_b A_a)γ_aγ_b C^-1)` and `Dspin=(γ·k C^-1)` give exact rational complex tests: for k=(0,0,−i,1), A=(1,i,0,0), the plus curvature block is ZERO, the minus block is diag(4,0), and Dspin_{L,R} has sole row1,col0 entry +2. Choose external right spin index0 (global index2). Their symmetrized right degree4 tensor is exactly the extreme target row5 above. Thus this complementary null polarization genuinely detects the mirror H coefficient, while the prior selfdual k=(0,0,i,1), A=(1,i,0,0) has F_R=0 and detects the non-mirror. Using raw ordinary B/O seven-cycle master with this new k sign and the SAME O highest, same ε projection, same source order, tests a possible raw mirror coefficient; no physical continuum mirror line survives Spin4 projection, and its gauge/contact allocation is nevertheless part of original raw H source dictionary. Independent profile and external spin derivative placements may each carry this mirror tensor, requiring the same three tests (with literal total derivative redundancy), not merely one scalar mirror coefficient.

Mirror E placement is NOT the left non-mirror Weyl SD-null. Its fully symmetrized four dotted indices eliminate the antisymmetric Weyl equation projection. In the free continuum two-particle form factor, writing gauge momentum k=ℓ_g ̃ℓ_g and spin momentum p=ℓ_f ̃ℓ_f, the two mirror field placements are proportional to
    T_R : ℓ_{g,α} sym(̃ℓ_g^3 ̃ℓ_f),
    E_R : ℓ_{f,α} sym(̃ℓ_g^2 ̃ℓ_f^2).
They are linearly independent for generic on-shell momenta with independent left spinors. Indeed contract the left output with a row killing ℓ_f but not ℓ_g, then one killing ℓ_g but not ℓ_f; each remaining symmetric dotted product is nonzero. Thus the free positive two-particle reflected response matrix on these two literal moving raw comparators is nondegenerate for suitable compact smearings, and the third profile derivative is calibrated by the same fixed-fh profile difference. This is NOT a fixed old renormalization theorem for arbitrary weight9/2 physical fields; it supplies additional independent raw H readers in the same finite weak model. Unlike non-mirror E, no onsite SD deletion is needed to distinguish these two physical spin placements in the separated free model. The total qO physical Spin4 projection removes mirror action as an independent physical output, but separate raw gauge/contact coefficients could still be nonzero and cancel. No inference of their absolute sizes.

Exact QQ(i) DAG with complementary k sign and independent physical derivative-on-curvature probe p=P_B=0 completed (327885 nodes, 92023 live). Full seven-cycle finite midpoint totals N2 −.0051785705334712415, N4 −.00836154800991152, N6 −.00390944243573434, N8 −.0030537839706243197 (imaginary roundoff ≤1e−17). Standalone replay check_np_QO_neutral_mirror_one_root_derivative_DAG_dec27.py. These are finite diagnostics only; no controlled continuum convergence interval, sign, nonzero physical mirror, or completed raw E/P mirror response. They establish that one cannot simply drop this H-allowed raw tensor in a finite midpoint model.
