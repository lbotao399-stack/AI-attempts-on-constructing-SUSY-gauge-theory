# Actual doubled target: original dual T and full exterior M,N identities

The actual hard two-link target starts with the exact diagonal quotient covariance, then uses the original odd soft histories. This supplies the remaining original §7.3(1)–(3) free exterior data, not merely the potential Hessian. Original primary November PDF 693327be07b624cd7c98344da10f6c6bab533fbb at revision 6ca21d98... §§8.2–8.7, exact (8.9)–(8.14), (8.20)–(8.23), Lemma8.5, (8.26)–(8.34). Preceding hard quotient note SHA 688e2c934cccccefc03b02c561f28baaf37829b196efd99ea3170c72e442b573 and actual nonlinear terminal initialization SHA 03c55e56d7846f1311dd8db39d94861982fd7ec831a4a03026cfe8e8ea82f4e8; all-support scalar source SHA f09908d3addd059452a69f9111ce30db4b38eb413ff684ea0214965e991ae81c. No full outer fit or native replay.

## 1. Exact original covariance notation and hypotheses after the hard target endpoint

At a true current soft step L, J, use the actual input diagonal G and output G' from the hard-seeded history, and the literal ORIGINAL f_{r,l}=b_l diag_{|I|=r}∏_{i∈I} e_{i,L}(k_l), b_l=b_L(k_l)^J, where k_l=(p+2πl)/L and e=sum forward shifts. Only the initial hard step has no smoothing/no noise; the current step is unchanged. Use physical counting normalization G'=L^-4 sum_l f_{1,l} G_l f_{1,l}^*+κ^-1 I. The star is analytic reversal/transposition (-p and reversed alias), actual real adjoint at real momentum. Every alias is retained once. At input level write normalized s=(2M_in)^2 Δ_f(p/(2M_in)), G_i=Ghat_i/s, and h(q)=q^*G^-1 q/s². This h is the function called e in the prior note; it is analytic nonvanishing, real positive. Output s' obeys s(k_0)=s'/L² exactly. H=diag_{i<j}(Ghat_i Ghat_j h)^−1, H'=analogous, and K=d1^* H d1, K'=d1'^* H' d1'. These are literal unmodified original metric formulas (8.11),(8.12), not a modified covariance.

The accepted hard quotient proof supplies the actual hypotheses of (8.10)–(8.14), with hard endpoint M_in=1, no input soft smoothing there, or cumulative width 2M thereafter: Ghat,H,h and inverses bounded on common fixed complex cube (width chosen before current L, neighboring J as original), regular remainder R bounded and nonnegative real, s≈|p|² real, s_l≥c(1+|l|²)/L² in modulus for nonprincipal aliases. The extra doubled high corners are paid by their true denominator even if their smoothing label l=0, as already checked. Thus
 ||G_l||≤ C_J L²/(1+|l|)^2,  |ρ_l^-1|≤C_J L^4/(1+|l|)^4,  ρ_l=s_l² h_l.
One-step soft box b_l and line factors have the literal original decay ω_J(l)=∏(1+|l_i|)^−J, and the individual line lower bound at l=0. The actual soft stationary column A_l is exactly the original centered response (8.15) with these G,K, as already verified, including correction making it analytic and periodic. The rooted frame/noise predictor is still the original §8.7 choice (depends on this current soft L,J and actual root/path geometry only, not on the initial quadratic action).

The identity f_{r+1,l} d_{r,l}=d'_r f_{r,l} follows from q_i(k_l)e_{i,L}(k_l)=q_i(p), hence includes phase/orientation reversal on every face. Physical adjoint has exact factor L⁴ when summing alias fibers of a mixed column, as in original §8.2. No additional doubled factor in this current soft step.

## 2. Actual dual T_l, principal pole cancellation and row/difference rates

Define at real punctured momenta, exactly (8.20),
 Π'=H' d'_1 G' d_1'^*,   Y_l=L^-4 b_l b_l^* ρ'/ρ_l,
 T_l=L^-4[ H_l d_{1,l}G_l f_{1,l}^* d_1'^* + Y_l f_{2,l}^* (I−Π') ].
Here Π' has range H'd'_1 and kernel ker d_1'^*, since K'G' is identity on transverse form v with q'^*v=0. This and f compatibility give the exact two identities (8.21)
 d_{1,l}^* T_l=L^-4 f_{1,l}^* d_1'^*,   T_l H'd'_1=H_l d_{1,l} A_l.
The gradient term in A_l is killed by d_{1,l}; no pole assertion from individual Π'.

For l≠0, substitute ρ'=s'^2 h', G'=Ghat'/s' in Y_l f_2^*(I−Π'). The numerator is b_l b_l^* h' times the analytic bracket s'^2 I−s'H'd'_1 Ghat' d_1'^*. The only reciprocal ρ_l^-1 obeys the above true bound. The two L^-4 factors (one inside Y_l, one outside) combine with ||f_2||≤C L² ω_J(l) to give complementary term bounded C L^-2 ω_J(l)^3/(1+|l|)^4 (stronger than needed). The curvature term has d1_l cost C(1+|l|)/L, G_l C L²/(1+|l|)^2 and f_1 C L ω_J; after L^-4 its bound is C L^-2 ω_J(l)/(1+|l|). Both contain common b_l^*, giving the simultaneous order J zero at p_i=0 for each l_i≠0. These are actual analytic bounds across every complex zero set of s', not absolute value estimates of meromorphic singular terms.

For l=0 set R^step=κ^-1 I+L^-4∑_{l≠0} f_{1,l}G_l f_{1,l}^*, a_i^step=L^-2 f_{1,0,i} f_{1,0,i}^*. Exact recurrence and s relation give
 Ghat'_i=a_i^step Ghat_{0,i}+s' R^step_i.
Y_0=b_0 b_0^* h'/h_0, and using the diagonal metric formula, the exact principal identity (8.22) is
 L^-4 Y_0 (f_{2,0}^* H' f_{2,0})_{ij}
   =(H_0)_{ij} (a_i^step Ghat_{0,i})(a_j^step Ghat_{0,j})/(Ghat'_i Ghat'_j), i<j.
Consequently H_delta=(H_0−L^-4Y_0 f_{2,0}^* H' f_{2,0})/s' is the analytic bounded diagonal symbol with numerator H_0,ij [R_i^step Ghat'_j+a_i^step Ghat_{0,i} R_j^step]/(Ghat'_i Ghat'_j). All factors bounded independent of current L. This is the same cancellation even when the input hard symbol is non-Wilson.

To check the resulting T_0 regular expression, f_{2,0} and f_{1,0} are invertible with the principal line bounds, d_{1,0}=f_{2,0}^-1 d'_1 f_{1,0}, and L^-4 f_{1,0}G_0 f_{1,0}^* =G'−R^step. Substitution gives exactly
 T_0=L^-4 Y_0 f_{2,0}^*+
       (H_delta f_{2,0}^-1 d'_1 Ghat'−H_0 f_{2,0}^-1 d'_1 R^step) d_1'^*.
Thus analytic on the fixed cube, bound C_J L^-2, and T_0(0)=L^-2 I on the FULL two-form space, other aliases zero. This explicitly cancels every principal complex zero, not just real p=0 or the gradient-free subspace.

Periodicity follows by alias permutation on real punctured overlaps and analytic continuation; orientation and reality by exact f_r cochain covariance and all actual scalar factors. For v≤J−2 fine differences, factor at most C(1+|l|)^v/L^v; absolute residue sum is bounded C_J L^-2−v by product decay. Fourier contour on fixed cube gives original exponential row bound and column L^4 larger. Counting-cell operator bound is C_J L^-v, because the alias square sum has the L^4 factor, not volume. The identities continue to harmonic p and arbitrary admitted periods. Define Ψ=H^-1 T H'. For each multi-index α, |α|≤J−2, divide by coarse q_i'^{α_i} and multiply by corresponding fine q_{l,i}^{α_i} in the alias formula: principal line ratio C/L for l_i=0, simultaneous b_l^* vanishing gives analytic quotient for l_i≠0 by the original fixed-width Cauchy division; at most four finite reductions. Its absolute row bound is C_J L^-2−|α|, so ∇_f^α Ψ=Ψ_α ∇_c^α on ALL coarse two-forms; Ψ d'_1=d1 A. These are literal original (8.23), including nonzero shifts and all complex poles.

## 3. Positive complementary metric: correct actual INITIAL terminal choice

Let Z0=H'^-1−T^* H^-1 T−κ^-1 d'_1 d_1'^*. As original (8.26), Z0 H'd'_1=0 by the exact T identities and Q1 A=I−κ^-1 K'. H'Z0 H' is closed on both cochain arguments, ordinary real and signed-coordinate equivariant. Its analytic bound before L uses the actual cell L^4 alias square sum from §2. Original Lemma8.5 yields H'Z0 H'=d_2'^* B0 d'_2 with bounded selfadjoint real B0. Therefore |<u,Z0u>|≤C1(J)||A_perp u||², A_perp=d'_2 H'^-1.

The fine complement C_f=d2 H^-1 T vanishes on H'd'_1; d2d1=0 removes the curvature part of T. On real p≠0, Π' bounded since s'≈|p|² and G'=Ghat'/s'. The principal complementary l=0 factor has size C L^-3 |q'| because ||f2,0||≤C L², Y0 bounded and d2,0 C|q'|/L. For nonprincipal l use ρ'=s'^2 h'=O(|q'|^4), rho_l inverse and b factors, giving bound C L^-3 |q'| ω_J(l)/(1+|l|)^3. Hence cell norm ≤C L^-1 |q'|, including L^4 physical square normalization. Ker A_perp=ran H'd'_1 for p≠0 by exterior exactness; ||A_perp u||≥c|q'|dist(u,ker A_perp), and both fine/coarse complement vanish identically at p=0. Thus ||C_f u||_cell²≤C2(J)L^-2||A_perp u||², exact original (8.28) with no missing harmonic mode.

Use original (8.29) modified inverse metrics
 Htilde^-1=H^-1+varsigma_in H^-1 d2^* d2 H^-1,
 Htilde'^-1=H'^-1+varsigma_out H'^-1 d_2'^* d'_2 H'^-1.
At EVERY ordinary soft output, choose varsigma(j')≥2+max(C1(j'),C1(j'+1)) before L, as original. At a later input use the same value previously assigned to that level; L large before coupling ensures varsigma_in C2(J)L^-2≤1. The modified metric agrees with H on exact curvatures: Htilde d1=H d1 and Htilde(0)=I; analytic real-positive by inverse positivity, same coarse bounds.

**At the actual terminal hard input T only choose varsigma_in=0.** There is no earlier soft output whose value must be used at that endpoint: its exact physical stationary action, metric normalization and r3/r4 were fixed BEFORE the variable index of a later soft blocking. The original positivity proof uses the fine addition only through the negative term −varsigma_in C_f^* C_f; taking it zero here strengthens the bound without changing any identity on exact curvatures. The terminal input is NEVER an output of a finer ordinary soft step, unlike all other levels. This explicit terminal variant preserves the actual fixed hard A_base and absolute weak cap chosen before the entire variable schedule. Assigning a potentially growing varsigma(J_T) at this endpoint without redoing its uniform bad-owner reserve would not be justified. No change to original ordinary levels or to the physical hard target.

With these choices Z_*=Z0+varsigma_out A_perp^* A_perp−varsigma_in C_f^* C_f satisfies Z_*≥A_perp^* A_perp and annihilates Htilde' d'_1, including terminal variant. Therefore F_*=Htilde' Z_* Htilde'≥c d_2'^* d'_2. Apply the actual original Laurent factorization to obtain F_*=d_2'^* C3 d'_2, bounded analytic ordinary real symmetric. On real ran d'_2, C3≥cI; at p=0 use limit tn with n real unit and divide by t². Every complex three-form in 4d lies in n∧Λ² for SOME real unit n (orthogonal to both real/imag parts of its dual complex vector), hence C3(0)≥cI on the whole three-form space. Near zero strict positivity extends; away from zero use orthogonal splitting ker d'_3 and complement, add a fixed large gamma d_3'^*d'_3 to C3, ensuring uniform positivity without changing F_* by d'_3d'_2=0. This is literal original (8.30)–(8.32) including harmonic data. Choose all constants before L; nothing depends on the later coupling delay.

## 4. Actual M,N full identities, lifts and remaining chronological scope

Take original J=(sqrt(c_d)I, ell)^t with ell=(Htilde−c_d I)^1/2, and J' analogous. Use the fixed c_d at hard endpoint as already chosen for its unmodified H. For all later levels choose c_d below real min as in original, uniform contour/strip for sqrt(C3) and ell. Write Π_J'=J' Htilde'^-1 J'^*. Exact original (8.33) maps on doubled coarse two-forms:
 M=( J Htilde^-1 T J'^*, κ^-1/2 d_1'^* J'^*)^t,
 N=( I−Π_J', C3^1/2 d'_2 Htilde'^-1 J'^*)^t.
Then M^* M=Π_J'−J'Z_*J'^*, N^* N=I−Π_J'+J'Z_*J'^*, hence total identity on ALL coordinates. Also
 M J'd'_1=(J d1 A,κ^-1/2 K')^t, N J'd'_1=0,
 M^*(J d1,−sqrt(κ) Q1)^t=0, sqrt(κ) M_n^*=J'd'_1,
by exact cochain identities and Htilde d1=H d1. They hold on arbitrary periodic lattices and harmonic fibers, not only a physical transverse test. Same-level analytic kernels have exp row/col; T mixed row C_J L^-2, col C_J L²; composition gives these for M_f, C_J for remaining rows. True original shortest lifted path tie and complete signed channels are attached exactly as §8.7.1, including positive-face conversion, endpoint roots, inverse adjoint paths and true winding. Mixed site-hit may cost C_L only at fixed L as original; before-L row/column constants unchanged. Actual rooted tree correction is already given by original free response with Q_r, preserving curvature; finite root path derivatives of the SAME nonlinear frame/noise predictor of §8.7.2 have the original local estimates independent of gauge initial data. The combined covariance identities are flat, while nonlinear path transportation defects require the original actual local estimates; no assertion they vanish at interacting V.

This supplies the original full exterior, stationary free and path-labeled quadratic input to the next actual soft step of the doubled target, together with actual terminated nonlinear initial data. The original §9.5 recurrence and stationary framework can now be used wherever the remaining exact local/admissibility/fit contracts are proved. The next outstanding source is the full physical one-step gauge/fermion recurrence on this new initial density: actual rough guard extension, shared normalized source and real/complex chart closure, original stationary loop running calibration through variable depths, and actual magnetic A/P comparison. No old one-grid equality, no substitution of the old β bare mass, no native replay, no score.

**Independent B7 NARROW ACCEPT §§1–4:** literal (8.20)–(8.22) double L^-4 and principal metric difference, physical cell L^4, C_f relative L^-1, terminal varsigma=0 strengthens deficit and preserves exact curvature metric (primary §17(17.2) admits finite nonnegative metric varsigma), actual full harmonic C3 positivity and (8.33)–(8.34) maps. Distinct initial and next c_d consistent. No nonlinear row identity or outer fit/replay.
