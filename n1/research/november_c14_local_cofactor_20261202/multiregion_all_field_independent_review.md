# Independent review of all-field multiple-region source locality

Reviewer: ChatGPT GPT-6 Astra Pro, /root. Human operator: Li Botao. Author: ChatGPT GPT-6 Astra Pro, /root/ward_mass. This is a distinct internal AI mathematical and scope review, not external human refereeing or formal verification.

## Verdict and reviewed bytes

**Accept the complete original source bound on every gauge field, at fixed negative mass bounded away from zero, with the exact regular-reference normalization.** Each pair of odd source regions supplies one exponential separation factor. The result removes the active-component separation event required by the preceding geometric cofactor estimate. It does not bound the damped partition relative to the original signed partition, prove the negative Ward sign, or admit a mass approaching zero.

| File | Reviewed SHA-256 |
|---|---|
| multiregion_all_field_locality.md | ff9742dcb52b30392ec1822a3f44077882ada24612b660f8c6ce53c936aab3e0 |
| verify_multiregion_all_field.py | 0cf022e2338dfe6e2dadf0255d2c210a82f2dcefa70ffcf20b89b6ea6afa6411 |
| multiregion_all_field_source_manifest.json | 027a74379fb579fec265d5b57833810ff8638ac142e9a693a32f2bf488369c54 |

The preceding packet at f9b86c00db02c463a7e0a8752ebb57c4b0ba2754 is unchanged. PR #268 inputs are pinned at 34fc34ff52a87cc1167109fe04b976ed222040a9 and retain their unmerged supplier status.

## Independent mathematical audit

1. **Complete analytic border.** I read the sparse-source elimination and saturated two-region antecedent. The identities for \(K(z)\), its full regular contact block and the exponential scalar give \(f(1)=p_R/p_*\) with the original ordering. The physical endpoint is never inverted. Its zeros remain in the full polynomial border, including nonzero saturated source coefficients.

2. **Paired spectrum and outer bound.** The resolvent identity gives normal \(D\), \(D^\dagger D=\operatorname{Re}D\), and unitary \(I-2D\). The squared normalized Pfaffian polynomial forces even multiplicity of every nonzero eigenvalue; the even dimension handles zero. Omitting \(j\) paired singular values costs \(e^{5j/4}\) and retains \(e^{-7\operatorname{Tr}(D^\dagger D)/64}\). Summing every even active source subset and its remaining regular contacts gives \((4e^{5/4}/g)^r\), including singular matrices.

3. **Weighted covariance constants.** The eight-hop perturbation costs \(g/8\); the weighted regular inverse costs \(8/(7g)\), and each active end costs \(8/(7\sqrt g)\). The active contraction changes by at most \(1/7\), so its inner inverse costs \(7/3\). The complete weighted covariance therefore costs exactly

   \[
   \frac8{7g}+\frac8{7\sqrt g}\frac73\frac8{7\sqrt g}
   =\frac{88}{21g}.
   \]

   Its unweighted norm is at most \(3/g\). The distance weight can start at any union of source regions. The onsite charge intertwiner commutes with the weight, and every temporal seam sign retains modulus one.

4. **Cross-region estimate without an extra region count.** In a fair bipartition, each ordered pair of distinct regions appears in the first-to-second rectangular block with probability exactly \(1/4\). Four times this finite matrix average equals the complete cross-region matrix. The resulting bound is \(352e^{-\alpha L}/(21g)\). This is a deterministic identity, not independence of gauge fields or active components.

5. **Exact parity order.** Every perfect matching has at least \(h\) cross-region edges when exactly \(2h\) regions are odd. The full Pfaffian polynomial in the cross coupling has a zero of order at least \(h\). On the circle of radius \(e^{\alpha L}\), its matrix norm is at most \(415/(21g)\). Dividing by the exact \(h\)-th power gives the complete factor \(e^{-\alpha hL}\) by the maximum principle. All regular contacts are retained; coupling one restores the original covariance.

6. **Endpoint and row volume.** The three-circle radii \(1/2,1,5/4\) give precisely \(\theta=\log(5/4)/\log(5/2)\). Both circle constants are below \(20/g\); the exponential comparison follows from \(e<3<(4/3)^4\). Orthonormalizing within disjoint regions restores exactly \(\sqrt{\det(RR^\dagger)}\). Dependent original rows give zero by exterior alternation. The resulting constants are explicit for every source degree.

7. **Signed normalization and independent histories.** I independently read the transfer comparison and curvature-reference normalization obstruction. The integrated absolute coefficient carries exactly \(Z_{7/32}/Z_N\). Transfer positivity does not make that ratio small. Two independent Ward histories retain its square and the sum of their separate exponents. For the original fixed-slice Ward readings each history has only two odd regions, so the new higher-region factor neither improves that exponent nor determines the numerator sign.

## Novelty and acceptance boundary

The saturated regular-reference antecedent treats two odd regions. The clipped-source antecedent already uses multiple-region parity with a different positive weight. This packet transfers that argument to the complete regular-reference analytic border, retains its damping, and calculates the constants and exact signed conversion. It claims that specific gain rather than authorship of the earlier parity method.

I also fetched the three relevant antecedents at live PR #268 head 2884479e96bbbca2c66eced24fe7853116d2fd2a. Their Git blobs equal the pinned versions. Its concurrent clover-source reduction is a separate workstream and was not edited.

The exact physical normalization cost and fixed positive lower mass magnitude remain decisive. This result does not satisfy the complete C14 or C18 criterion and does not close B08.3.3. No score-ledger change is supported.

## Source audit and replay actually run

I independently read all six source files in the manifest and verified the cached Git blob hashes. I ran:

    python3 -I -B n1/research/november_c14_local_cofactor_20261202/verify_multiregion_all_field.py --source-cache /workspace/scratch/5efe8a5d4b15/source-cache --json

Result: exit zero; **456 exact rational-complex checks**, including **24 complete native endpoint borders**, **8 nonzero singular saturations**, **12 controls detecting omitted regular contacts**, **72 inner Schur comparisons**, **3 empty-active controls**, both nonzero vacuum signs, **180 finite bipartitions**, sharp parity orders \(h=1,2,3\), and **6 immutable source-blob checks**. The output agrees with the author's receipt.

The finite matrix and finite-measure fixtures check identities and negative controls; they are not samples of the physical Wilson gauge law. The all-field inequalities rest on the analytic proof. No Haar simulation, continuum computation or Lean build was performed.
