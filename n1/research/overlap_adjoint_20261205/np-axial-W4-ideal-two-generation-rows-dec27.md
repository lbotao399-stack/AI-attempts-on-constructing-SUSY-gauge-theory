# Exact ideal two-step axial graph age transfer and selected second-generation stationary rows

Research-only. No repo/score writes, no total stationary W4 or physical current coefficient. Extends np-axial-W4-ideal-one-generation-conditional-dec27.md explicit rooted covariance and angular path formulas and np-axial-W4-Ward-P3-bare-contraction-dec27.md convergent age functional. L=3,J=6,κ=1 small linear cover diagnostic, not full admitted physical period or actual fitted trajectory.

## 1. Two-open age transport through centered source alias maps

For any pure wedge sufficiently transverse to plus, its graph X:P_+→P_- is K_-+ (mixed centered word identity from Words(1),(2)). Write H the occupied projector and C=(1−H)δH H tangent. Inclusion I_f=P_++X:P_+→Ran H and quotient J_f=P_-−X P_+ annihilates H. Then δX=J_out C I_in exactly even for complex graph variations: varying occupied vector (u,Xu) by (0,δXu) and orthogonally projecting yields C; J annihilates the removed occupied component and P_+H I=P_+. Conversely graph tangent recovered by C=(1−H_out)P_-δX P_+H_in.

At second flat spin column s(k)=w4(k)/√L spin blind, centered source covariance linear transfer K_c=Σ s(k_out)K_f(k_out,k_in)s(k_in) and X_c likewise. Thus inherited graph age two-open map is exact

 C_c(q',q)=Σ fine aliases E_p† C_f E_h,
 E_p†=s(k_out)(1−H_c,out)P_- J_f,out,
 E_h=s(k_in) I_f,in P_+ H_c,in.

This expresses paired ends directly in Fourier graph coordinates (away singular p; physical analytic limit by Bands and exact rectangular transfer). No gauge derivative of the second column in **inherited** four-slot principal transport, since primitive W4 already grade2; apply four open ends to square of first graph. Compare computation with direct composed K derivative. Free width L² covariance from direct smooth size M=L² box also equals composed step covariances: box product telescopes, normalization (1/√L)^2=1/√M.

Numerical analytic-cover two-step validation:
- external final q=(.07,.11,.13,.17), initial gauge wave ℓ=(.13,.21,.17,−.09). Direct δK2→paired C2 vs graph ends above max discrepancy 6.54614e−17, direct/general graph discrepancy4.50e−17, graph norm.2270795.
- q=(.01)^4, ℓ=(.2,−.14,.09,.04): discrepancy2.40665e−15, direct/general2.40729e−15, graph norm.4640695. Width L² free comparison asserted ≤2e−9.
These test an individual inherited linear gauge row including all first and second spin aliases, not a covariance sum over all ages. Formula in preceding conditional note applies to full age W4 projection by covariance of these transported rows.

## 2. Actual second classical stationary input derivative

At first gauge step rooted conditional Hess H_slice=K+κQ_r†Q_r, stationary linear response from coarse mode B is A_tr=H_slice^-1 κQ_r† in active non-tree residue coordinates, then transform to normalized fine alias coordinates. Coarse gauge Hess K1=κ I−κ²Q_r H_slice^-1 Q_r† (Schur stationary energy; check K1 d′=0). Gauge defects in input classical graph derivative at next generation are not replaced by free-band derivative: at first centered source graph K_1, implicit stationary response gives exact full linear gauge jet

 δK_1(k+p,k;β_direction) = Σ_{fine gauge aliases ℓ,ν} DK_1(k,p;ℓ,ν) A_tr(p)_{ℓν,β_direction},

where DK_1 literal bare first source derivative via inverse D and gauge transport S derivatives is implemented in prior checker, all Fourier normalizations same. This incorporates actual stationary G_1 curvature graph at level1 (not merely its reference H_L derivative). Use K_1 and δK_1 as input to second centered-spin column first derivative: for intermediate gauge wave ell, all level1 spin aliases k,k+ell, second path moments; δK2 computed by same formula L^-3 Σ[w'w δK1 + M w K1 − w' M* K1']; coarse graph via paired D or general graph map. A complete second conditional W4 generation would also compute second gauge slice Hess using K1(aliases) and exact Q_r, then contract all 81 gauge alias rows over p. This note computes selected nonprincipal second gauge rows only, actual first stationary derivative included.

Numerical q2=(.1)^4:
- ℓ=(2π/3,0,0,0): second stationary graph norm0.0024271036617138785, root-gradient read2.762083185108404e−17, direct paired/general graph agreement2.9815862959902735e−18, first Hess gap0.032061725332951665.
- ℓ=(2π/3,−2π/3,0,0): norm0.0013211478901598685, root read3.872444375434598e−17, paired/general2.1142383548369624e−18, first Hess gap0.027056973241535526.
Both ell aliases have final coarse momentum p2=0, hence root gauge variation vanishes; this is the expected independent source Ward test. Graph rows nonzero for transverse gauge perturbation, so second-generation stationary corrections cannot in general be replaced by zero. No claim these are enough for actual W4 average.

## 3. Reproducible code

Both exact matrix formulas use donor gamma/spec helper check_overlap_q_hessian.py pinned SHA256 b7cc719ee3565bad4549e8de01c3248a235de88d3f20f63941e1a300b85dec22; Python NumPy, OPENBLAS_NUM_THREADS=1, PYTHONDONTWRITEBYTECODE=1. No repo edits. Gauge/smoothing and spin source formulas as earlier conditional note.

Age transport code:
The exact selected-row checker is `check_axial_W4_two_generation_age_transport.py`.

Selected stationary second row code:
The exact selected-row checker is `check_axial_W4_two_generation_selected_rows.py`.

Remaining: full conditional second covariance contraction across alias pairs and coarse p; infinite-age stationary gauge/fermion vertex and W4 sum; finite source Ward map and W2/placement cancellation. These are concrete new tests, not completion of physical NLO or nonperturbative effect.
