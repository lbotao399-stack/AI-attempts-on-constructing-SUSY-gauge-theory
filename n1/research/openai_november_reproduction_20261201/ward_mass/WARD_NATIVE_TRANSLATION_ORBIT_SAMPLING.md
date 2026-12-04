# Translation-orbit sampling of native Ward marks

At fixed cutoff keep the original two AP arcs, original mass and coupling, complete gauge contacts, both spin readings and the oriented Majorana Pfaffian. The numerator and denominator use two independent **gauge histories**. On one history, translate source and sink together by a temporal origin \(g\in\mathbb Z/N\); keep their clock separation and spatial propagation. Implement the original AP seam/fermionic transport when a source crosses the seam. A bare clock relabeling with periodic fermion replacement is not this translation.

Let \(G_g\) be the complete oriented raw vector at this origin (including the same vacuum p), and \(F_g=W G_g\) for that path's exact unnormalized importance weight W and fixed common positive scale. Under the actual weighted endpoint law, every translated vector has the same mean by finite-volume invariance of the original field and AP boundary condition (seam-preserving lift and complete source translation). Thus \(\bar F=N^{-1}\sum_g F_g\) has that mean. This is a projection over positions on a *single* native field, not a new gauge ensemble. No invariance of the unweighted annealed path generator is required for this equality. If the original time weights are fixed and nonuniform for a particular observable, preserve those weights instead; do not impose translation averaging on a genuine external time-dependent source.

## Same-path stratification and certified residuals

Produce a cheap vector \(A_g\) for every g on the same path, optionally just a shared orientation or a deterministic approximation to selected source solves. Divide the orbit into nonempty strata \(S_h\) of sizes \(N_h\) using cheap information, before drawing independent uniform subsets \(J_h\subset S_h\) of fixed sizes \(n_h\in[1,N_h]\) without replacement. For every selected origin compute the full \(F_g\). Return the common vector
\[
 Y=\frac1N\sum_g A_g+\sum_h\frac{N_h}{Nn_h}\sum_{g\in J_h}(F_g-A_g).
\]
Any residual included cannot have zero inclusion probability unless proved zero and omitted exactly. Frozen pilot choices, or choices depending on the cheap data of this path, preserve conditional unbiasedness. Scores used to choose strata are not treated as unbiased clover values. With \(R_g=F_g-A_g\), let \(C_h=(N_h-1)^{-1}\sum_{g\in S_h}(R_g-\bar R_h)(R_g-\bar R_h)^T\) for \(N_h>1\) and use zero for singleton strata. Exactly, conditioning on the complete underlying path and cheap computation,
\[
 E(Y\mid\mathrm{path})=\bar F,\qquad
 \operatorname{Cov}(Y\mid\mathrm{path})=\sum_h (N_h/N)^2(1/n_h-1/N_h) C_h.
\]
For the covariance formula, the inclusion indicator within a stratum has mean \(n_h/N_h\); a distinct pair has joint mean \(n_h(n_h-1)/(N_h(N_h-1))\). Expansion with the centered vectors gives the displayed factor. Different strata are independent conditional on the path. Add \(\operatorname{Cov}(\bar F)\) by total covariance; heavy fluctuation between fields may dominate even if origin noise vanishes.

Certified ranges and arithmetic act on the **combined transformed residual**. If all \(H R_g\) in one stratum lie in a registered component box, their sample mean lies in the same box, without an inverse \(n_h/N_h\) blowup of the coordinate width in this estimator. In native original units include W, any prior transition controls, and the Pfaffian/source arithmetic errors exactly. Nearly constant directions may be used as cheap predictions but not presumed. If computing the Pfaffian once per history, its vacuum coordinate may be exact for all origins while cofactor blocks are sampled. Count the independent path + oriented sea costs, not just selected origin evaluations. Use a separate same-path time pilot and validate using independent complete (Y)'s.

Two history estimates for P or the true determinant may reuse the same subset across coordinates and separate lags *within* a history; never treat two origins of the same history as two gauge histories. For independent path pairs, unbiasedness is retained when applying the symmetric native U-statistic to these outputs. Variance may not be estimated by treating 36 origins as independent fields. For equally weighted invariance the translation variation of the true mean is zero, but nonzero empirical variation on a matched finite panel is possible. These formulas do not certify that such a panel has the original sampling law.

The 7,512 exact replay checks verify per-path vector means and pair covariance after enumerating all stratified selections, including a nonzero finite-population correction. This is a variance-engineering method, not a measured heavy sign, origin-independent uncertainty margin, or score increment.
