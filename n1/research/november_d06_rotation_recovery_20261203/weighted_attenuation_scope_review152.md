# R152 distinct root review of the weighted L1 annular attenuation refinement

D06 Issue #300 / evidence PR #303, Wilson–Majorana original, human Renko6626; input 34819983aac836027f753b9df51711f25d118d04. Root authored smeared_transmission152.md; the author of its separate refinement is native Astra r152_smeared_ref. This is a review of that different weighted-layer-cake strengthening, not an independent self-review of the root's original proof. No D06 closure, other route, or Codex.

Check: for the actual normalized block profile X under the R134 constrained MGF, (1) and its Chernoff derivation give for u>=1
  P(|X| > C[ sqrt(B_m u) + (beta/r²) u ]) <= C' e^-u.
For ΔX on two independent same-mass replicas, a union bound gives the same tail with constants, also for complex real/imag parts. Thus Z=|ΔX|² obeys P(Z>A u+D u²) <= C' e^-u, with A=C B_m, D=C beta² r^-4. This comparison does not assume independence between the source and transmission weight.

For every random 0<=w<=1, set s=E w. If s=0 the weighted integral vanishes. Otherwise let u0=log(e² max(1,C')/s)>=2, z0=A u0+D u0². Split Z into min(Z,z0) and its positive excess. This yields
  E[w Z] <= s z0 + ∫_(z0)^infty P(Z>z) dz
           <= s z0 + C'∫_(u0)^infty (A+2D u)e^-u du
           <= C s [A u0 + D u0²].
The change of variable is legitimate for positive A=B_m constant factor (B_m>=1); if D=0 it is simpler, no issue. Weighted Cauchy-Schwarz under the finite measure w d(mu⊗mu) gives the product bound. For w=|T| W, W 0<=W<=1 invariant under layer swaps and shellwise gauge frames, the signed R151 expectation is bounded by
  C s [ B_m log(C/s)+(beta/r²)² log²(C/s) ].
This is valid without knowing the sign or distribution of t and without exchanging expectation with log. It uses the true same-law normalized smeared sources, not raw pointwise marks. One may choose C>=e², so s log(C/s) and s log²(C/s) are nondecreasing throughout [0,1] and replacing s by a deterministic upper bound is safe (zero by continuity).

Apply the exact dyadic pair kernel factorization and count of the author's original theorem. For any pairwise supremum of actual s values at that shell, the assembled physical estimate is
  C_psi a² r⁴ [B_m s log(C/s) + beta² r^-4 s log²(C/s)].
In particular uniform s(r)<=poly(beta) r^(-2-delta), delta>0, suffices on the R150/R151 far calendar (r≫poly(beta)). Use monotonicity to replace the tiny actual s by this bound clipped at 1, and log r ≤ C log N. The logarithms cost polynomial beta only and can also be absorbed in a smaller positive delta margin. The second term has no r⁴ price. Thus the previous q>1 Hölder loss can be eliminated in the sufficient probability criterion: even strong-sector event probability P(H<(2+delta)log r) bounded by poly(beta) r^(-2-delta) suffices; the complement has |T|<=r^(-2-delta) irrespective of its probability. No estimate of that probability or s is implied.

For a mass-averaged centered kernel do the weighted moment at each actual mass and integrate the entire term including B_m and s_m. A uniform s upper bound allows E_m B_m≤poly(beta). No substitution of separate averages in a product when s_m depends on mass. This review concerns H3 scalar angular sum up to previously paid complete direct-loop and contact errors; it cannot be used for raw stress or E14 long predictors before a separate true source moment estimate.

Independent exact finite weighted layer-cake reference checker verify_weighted_attenuation_ref152.py used finite geometric tails and arbitrary correlated masks incl. near-terminal tiny masks: 1765 exact rational inequalities passed, covering overshoot and monotonic budget. This is only finite inequality evidence. The actual analytic sub-gamma tail, R151 replica representation, and dyadic smooth partition are mathematical derivations reviewed at their stated scopes, not numerical simulations. Review verdict: pass. The remaining actual transmission moment bound still needs proof.
