# Replayable interior norm budget for one native D4 arm

Use the same authenticated β8, m=0, original AP quiet seam, positive uncut Z=Tr_phys T^6. Do not apply to a raw temporal-link or orbit mask. Below budgets refer to one arm before multiplying by (2κ)/(2V_s) and combining native spin channels. Let signed retained LP certify positive lower margin m=0.0005 (or minus with sign reversed) and reserve coefficient allowance eps=0.000001 plus a high-mode arm tail budget tau=0.00025. Strict sign after both is then guaranteed with at least .000249 margin.

For the original source split A=R†M, B=S M, put L=||∇A†||_HS/√Z and R*=||∇B†||_HS/√Z. At marked cutoff N, the exact physical endpoint tail estimate and native energy comparator give tail≤d_N L R*/(6 J_N), with J_N a certified integer floor of −log u_(N+1). This is a common original Z denominator; factor 6 comes from H_e≤n(n+2)/6.

Define upper primitive products after summing same-family contributions by triangle bound:
  a_L=||∇W_B||∞ ||K Y_L||_HS/√Z,   b_L=||W_B||∞ ||K½Y_L||_HS/√Z
  a_U,b_U analogous sums for all right branches with *untagged* final heat, preserving ordered signs before the optional triangle bound.
  a_j=||∇V||∞ ||K½Y_j,vec||_HS/√Z, b_j=||V||∞ ||K½Y_j,vec||_HS/√Z for j=0,3, including true Clifford/color coefficient and other source marks in each interior bundle, but EXCLUDING the native 1/(2β) for that leaf.
Then L≤a_L+c1 b_L, R*≤a_U+c1 b_U+[(c1 a_0+c2 b_0)+(c1 a_3+c2 b_3)]/16, where c1=2.266≥√native first heat constant and c2=11.101≥√native Hessian constant. Port center neutrality required (both ends, including exposed adjoint channel); otherwise universally safe c1=2.377,c2=11.560. Split counts fixed by original D4, not arbitrary partition. A dagger indicates adjoint and source/color tensors remain bundled for Cauchy.

In the verified center-neutral case L R* may be as large as 2,262.35 (N24), 21,350.18 (N32), 14,313,315.17 (N44), 6.171299906e11 (N64) at the chosen arm-tail budget. Uniform sufficient cap on every one of the eight primitive products above is respectively 11.84,36.38,942.18,195638.43 (rounded down by rational square test). Less conservative candidate receipts use actual individual products: for given L>0, allowed residual right bound equals 6 J_N tau/(d_N L) minus measured untagged a_U+c1 b_U; compare sum of exactly two tagged contributions to that residual. This is an admission threshold, never a measured denominator or gradient for actual thermal D4.

Independent replay receipt (one row per original spin/source arm):
  identity = exact source/transfer SHA, beta and rational m, Nt/Ns, AP original Z certified interval with same normalization pin, marked spatial bond and quiet-seam t5→0 topology, cutoff represented by exact highest-weight N, Wilson spectral table SHA, retained signed LP dual and strict lower margin, coefficient outward budget.
  proof-port = orientation and identity of each ordered source half; untagged right combined source list; both tagged future leaves at y,y+i, direction L/R, 1/(2β) excluded from bundle; proof of actual center-neutral support or fallback.
  bounds = rational outward uppers of local norms and actual matched HS² central contraction bounds for each primitive (with one common Z lower), trace/evidence path/SHA for every bound. Build outward products, pass ordered vector [aL,bL,aU,bU,a0,b0,a3,b3] to check_arm in e07_interior_margin_budget.py. Recompute d_N, J_N with rational checker; verify tau used in final LP covers sum of original channels in correct units. Missing source/exterior/Z or unbounded interval gives UNKNOWN, not a passed numeric tail.
The checker gives exact threshold arithmetic. No samples, GPU, Git or claimed full AP value.
