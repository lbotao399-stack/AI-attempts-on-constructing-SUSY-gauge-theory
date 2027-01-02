# Explicit aligned two-open kernel constant on the actual measured prior cohort

This supplements the already verified prepared E weighted input and exact finite-mesh normalization. It uses the actual original short-cancellation source, with genuinely same incoming cumulative width and same free particle/hole end kernels, retaining only the true two position moments. It does not replace the actual protected field-dependent difference or common guard alignment.

Sources: overlap_occupied_cancellation_dec24.md blob cd213eb... §2, overlap_occupied_inherited_dec24.md blob 69098102... §4, overlap_schedule_bands_dec26.md blob 74bd292239c35addb62e0774ca61a0914f78a452 §3(7), original ActualOldNativeSignedMixedDifference432 (signed inverse step to stored predecessor), original prepared E source and ACTUAL-HISTORICAL-PREPARED-E-WEIGHTED-FLAT-ALIGNMENT.md. The output stencil reset is ACTUAL-MEASURED-PREPARED-E-MESH-FIT.md. Current actual short roster must use final complete previous support, previous output b and m for the CURRENT incoming step, true all-good flat identity. With the actual variable schedule the old output short cutoff is intentionally the next incoming actual L, not automatically its generating ratio.

Let actual k be the prepared signed opposite-charge input matrix kernel, J=(1-P_M)kP_M on that SAME incoming cumulative band. By actual Fourier strip and weighted convolution with w_rho(z)=(1+|z|_1)^2 exp(rho |z|_1), let B be the product of the two true band kernel masses (including identity branch of 1-P_M if used). Then ||J||_rho<=B ||k||_rho. The true all-good prior E measured anchor bound eta implies h^2 ||k||_rho<=64 eta by actual chosen-anchor partition and tied signed lifts; no raw q positive sum. The two actual projected moments exactly vanish:
  sum_z J(z)=0, sum_z z_mu J(z)=0.
These are lifted conditions (not inferred from W_q alone).

## 1. Exact ordered finite difference with negative stored steps

For the true signed coordinate representative w of z, of length n=|z|_1, write its steps s_j=eps_j e_mu_j, eps=±1, prefix p_{j-1}=sum_{i<j}s_i. Put l_j=p_{j-1} for a forward step or p_{j-1}-e_mu_j for a backward step. Then T_{s_j}-1=eps_j T_{0 or -e_mu_j} Delta_mu_j where Delta=T_{e_mu}-1. Direct telescoping gives
  T_z-1-sum_mu z_mu Delta_mu
       = sum_{j=1..n} eps_j (T_{l_j}-1) Delta_mu_j.
Each l_j has an actual coordinate path using at most j signed steps (prefix plus backward step when needed), and a second identical telescoping expresses (T_lj-1) in first differences. Thus the exact remainder is a signed sum of at most n(n+1)/2 <= n² translates of products Delta_alpha Delta_mu for n>=1. The internal shift magnitude can be bounded by n+1 (or conservatively 2n+2 as in original). n=0 gives zero. No matrix factors commute past J: the difference acts only on the second end. In the full infinite fine x sum, move one difference by shifting the summation variable on its actual lift. For any translation u,
  sum_x A(x) J(z) (Delta_alpha T_u f)(x)
     = -sum_x (Delta_alpha A)(x-e_alpha) J(z) (T_u f)(x).
This is exact for possibly noncommuting matrices, with no signs beyond the predecessor and adjoint orientation. All sums absolutely converge by the true end Fourier decay; finite torus periodization uses the same AP winding product, not an artificial unsigned periodic x shift.

## 2. Explicit shifted-cell bound

Let actual free end columns (d=0,1 fine differences) have cell offset square-norm positive arrays for fixed coarse displacement v:
  A_d(v)=(sum_{r in actual centered L-cell} ||nabla^d E_p(Lv+r,0)||²)^(1/2),
  H_d(v)=(sum_{r in actual centered L-cell} ||nabla^d E_h(Lv+r,0)||²)^(1/2).
By the actual variable spin history End(7), Fourier contour at the true step followed by rooted cell reindexing gives a common pre-ratio constant C_end such that
  sum_v (1+|v|_1)^2 exp(rho0|v|_1) A_d(v) <= C_end L^(1/2-d)
and the same for H, d=0,1, using the true fine difference across cell boundaries. In fact with true per-residue fine column bound L^(-3/2-d) at coarse exponential v, the L^4 residue count contributes L² on the square norm, exactly L^(1/2-d). The old actual centered signed paths and AP lifts are retained. Do not infer this from a merely summed matrix row without the supplied free end bounds.

For a shift u, write parent(x+u)-parent(x)=a. Each coordinate a is one of floor(u_mu/L) or ceil(u_mu/L), so at most16 choices and |a|_1<=|u|_1/L+4. The offsets on each branch map injectively by the actual common translation. At fixed branch a, write the other coarse endpoint as Y=X+a+v (sign immaterial to norms), use Cauchy-Schwarz over the actual shifted offsets, and weights
  w_rho'(Y)<=w_rho'(X) w_rho'(v) (1+|a|_1)^2 exp(rho' |a|_1).
For rho'<=rho0, (1+|a|)^2 <=25(1+|u|/L)^2, exp(rho' |a|)<=exp(4rho0) exp(rho'|u|/L). Therefore the exact two-end shifted bound including BOTH row sums is
  400 exp(4rho0) C_end² L^(1-d1-d2)
      (1+|u|_1/L)^2 exp(rho' |u|_1/L).
This explicitly supplies the original (4) on the actual centered cells. There is no hidden number of roots or L^4 beyond the actual square norm.

Call the fixed prefactor C_b. For n<=L, after transferring one difference, |u|<=2n+3<=5L for L>=1 and n>=1. Use d1=d2=1. Thus the contribution of each z before ||J(z)|| is <= C_b*36 exp(5rho0) n²/L. For n>L, leave the exact remainder as T_z-1-sum_mu z_mu Delta_mu. Its first translated term costs C_b L (1+n/L)^2 exp(rho' n/L) <=4 C_b n²/L exp(rho n) for rho'/L<=rho. Its unshifted term costs C_b L<=C_b n²/L. Its linear term has one fine difference and total coefficient sum n, hence <=C_b n<=C_b n²/L. Thus all shifts, including genuine long ones, are paid by only the original weight (1+n)^2 exp(rho n). Combining both cases gives
  ||K||_rho' <= [C_b max(36 exp(5rho0),6) B / L] ||k||_rho,
where K is the actual whole aligned flat inherited kernel. The adjoint/column order is identical by swapping true ends. In particular h²||K||<=64 C_b max(36e^(5rho0),6) B eta/L. This uses no fourth moment and no positive physical mass gap. All actual output slot cover/canonical same transporter, common guard, profile tail, assigned owner and protected curved difference estimates remain separate and may not be silently dropped. The proof is deterministic for the whole finite-source signed kernel prior to restricting output to its short physical box. No native replay or score.
