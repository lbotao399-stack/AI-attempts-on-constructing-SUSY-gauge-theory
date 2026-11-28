# Odd-scale original AP source-contact residue and physical summability

Scope: exact source algebra on original Wilson--Majorana AP fields; no new numerical Ward points or accepted score. B08's separately opened conditioned normal-flux proof is source-pinned in B08-FLUX-PROOF-SHA.txt. Lattice side L below is an odd integer admitting the native disjoint forest tiles; it is not the B08 odd insertion.

## Native geometry and exact source residue

On each L^4 tile with V=L^4 sites, write T_x for the unitary rooted spin/color transport (AP sign included where needed). Q f = V^(-1/2) sum_x T_x f_x, so QQ*=I, P=Q*Q is an orthogonal projection, and R=I-P. In root frame g_x=T_x f_x and mean gbar=V^-1 sum g_x,

    ||R f||^2 = sum_cells sum_x ||g_x-gbar||^2
              = V^-1 sum_cells sum_{x<y} ||g_x-g_y||^2.

This is invariant under changes of the root's orthonormal basis and under site-gauge transformations of both source and forest transports. A unit native one-site source has retained squared mass L^-4 and residual squared mass 1-L^-4; AP signs do not change it. The ordinary exact Neumann-grid product Poincare constant [4 sin^2(pi/(2L))]^-1 controls this variance by the sum of squared nearest-neighbor differences in the *common root frame* (product path-Laplacian gap). Replacing these by raw covariant nearest-neighbor differences requires controlling forest-versus-link holonomy; that substitution is not made.

## Two exact terms, no contact dropped

In native Gaussian blocking set A=D_f+Q*Q, D_c=L(I-Q A^-1 Q*). Direct block inversion on the invertibility domain gives the marked Green form

    x* D_f^-1 y = x* A^-1 y + L (x* A^-1 Q*) D_c^-1 (Q A^-1 y).

Here x,y denote the literal source rows with their Majorana C/spin conventions included in the respective setup. Full skew Schur congruence gives the physically oriented normalized Pf relation p_f=p_A p_c / L^(n_c/2); raw source derivatives are read as oriented cofactor products, including extensions through coarse Pf zeros where A invertible. The first term is a fine covariance contact, not absorbed by the second. Hard plane elimination is a different construction: when one source has exactly no deleted fermionic support, direct deleted covariance there vanishes, but also the retained form must use lifted rows. The actual Gaussian block integrates all fine variables. Even R x=R y=0 does not kill the aligned direct contact (P x)* A^-1(P y).

If gamma=minimum singular value of A is positive, put r_x=||R x||, r_y=||R y||. The error from omitting R source pieces in the direct contact is bounded by

    d = gamma^-1 (r_x ||y|| + ||P x|| r_y).

An alternative keeps the RR term at gamma^-1 r_x r_y and bounds the mixed terms by gamma^-2 ||[D_f,P]|| (r_x ||P y||+||P x|| r_y), because [A^-1,P]=-A^-1[D_f,P]A^-1. Source-specific commutator bounds can be used, but smooth source smearing does not prove the operator commutator small. Neither bound controls the aligned contact replacement nor the lifted row difference.

## Physical same-source acceptance and B08 flux

For the original spatial-summed J times same magnetic chi spectator, use engineering factor g_a^-2 a^-4 before optional operator matching/renormalization. On one adjacent AP step use time norm a sum_t, not an unweighted sum or a pointwise derivative. With signed native Z_a>0, the absolute majorant for omitted residue contact is

    a sum_t g_a^-2 a^-4 integral e^(-S) |p_f| d(t,U) dU / Z_a.

Here the coefficient on each mark retains original common *signed* Z_a. Absolute weights appear only in this inequality and are not renormalized to change gauge law. At zeros the raw cofactor identity is the primary object; applying an inverse bound requires a verified nonzero gamma on the region or a separate raw cofactor majorant. Add independent errors for the aligned contact and for transported/coarse rows under the same physical current. The previous AP interpolation lemma makes these physical time-current error norms summable across steps; one inverse power a is saved before this test.

For example, on fixed physical circumference and bounded L, a bounded signed-to-absolute distortion, gamma >= c a^nu, raw x,y norms O(a^alpha), O(a^beta), and relative residuals O((La)^s) make this contribution O(g_a^-2 a^(alpha+beta-4-nu) (La)^s). Along geometric refinement, a positive total exponent suffices with at most logarithmic g_a^-2 growth. If L grows, use the actual series and cutoff-dependent gamma, not this bounded-L shortcut. A native point source fails the positive-s premise; smearing complete singlets preserves gauge invariance but does not prove the premise or handle all scale-dependent operator mixing.

B08 conditioned Ward comparison has two columns. This proof belongs strictly to **source matching**, accounting for the direct fine covariance and propagated source in the first column. With the original odd derivation and invariant test psi on coarse map P_gauge, column two additionally contains the raw source-marked term integral (d psi)_(P_gauge(U))[Q_xi P_gauge] L_inserted dmu_bare, or corresponding derivative of a smooth conditioner. This is a coarse normal flux, not the direct Green contact above. P_gauge need not preserve Q_xi directions; the independent nonconstant first-loop control rules out automatic tangency. Unconditioned psi=1 kills flux weakly but does not settle any nonconstant conditioned test. Use the same original signed raw normalizer and compare source/flux columns before forming nonlinear Ward determinant combinations.

Unresolved supplier: actual matched adjacent physical scales with same source/observable support and contact assignments, common oriented Z or a controlled ratio, scale-uniform contact/transport/comparison errors under the genuinely interacting matched measures, and a separate summable normalized marked normal-flux comparison for nonconstant tests. No fixed N6 sector sign, cell identity or exact elimination of one frozen law provides that supplier.

Cold: python3 -I -B -W error CHECK.py | cmp - RECEIPT.json. Exact controls cover L=3,5,7,9 and the two-term skew inverse showing direct=-1, propagated=-1, sum=-2; these verify algebra only.
