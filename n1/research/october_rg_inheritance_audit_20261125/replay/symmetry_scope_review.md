# Independent AI scope review of the symmetry contribution

Issue #110. Date: 2026-11-25. Human operator: Li Botao.
Reviewer: GPT-6 Astra Pro `lean_replay` agent, distinct from the
`symmetry_audit` author. This is AI mathematical review, not human refereeing
or a Lean proof of the symmetry note.

**Decision: PASS at the bounded scope below. No milestone completion or score
change is justified by this review.**

Reviewed note:
`symmetry/symmetry_audit.md`, SHA-256
`51861b2dadb9ee6d3e3f2930bdce76d296e1d2d219e94083e59f90bc7359e76b`.
Reviewed verifier SHA-256:
`7746792cd307ad7adae349bc031967e28137a42ea89f35b786bfc2fe3c1eda80`.
The independently rerun certificate is byte-identical to the author's
`symmetry/certificate.json`, SHA-256
`e86b48cf8f45f030b7d3b412cd987775aad46915fbb7ae9f6d23148dd1bc76f7`.

## Mathematical checks

1. The charge-transpose signs give six zero-derivative Majorana matrices and
   ten one-derivative Clifford matrices per derivative direction. The raw
   span is therefore `1+6+40+21=68`. Independent axis reversals eliminate the
   degree-three and degree-four masses, all off-diagonal one-gamma derivative
   terms, every two-gamma one-derivative term, and every product of distinct
   curvature planes. Spatial permutations leave one mass, two kinetic and two
   curvature coefficients, plus the vacuum. This gives six thermal invariants.
   Full four-axis permutation symmetry identifies the two kinetic and the two
   curvature coefficients, giving four invariants. The latter is explicitly
   conditional on the full geometry/spin-structure/kernel action. These are
   local tensor dimensions, not an assertion that the old forest action is
   ordinarily covariant or that these are all independently generated physical
   couplings.

2. The common-tag example is exact: its density is `1+xy/4`, its marginals have
   mean zero, and its connected correlation is `1/4` at arbitrary separation.
   Independent tags give density one. This disproves a general inference from
   global orbit averaging to local connected activities; it does not disprove
   October's actual construction with local site and bond tags.

3. For the centered fermion block, the root endpoint is exactly `I/9`, so its
   Gram contribution is `I/81`. Every other endpoint gives a positive Gram
   matrix. The upper bound follows from the exact variance identity for the
   24 coisometries. Thus the inverse square root is globally defined on the
   real compact gauge domain. The polar correction gives coisometry by direct
   multiplication. It is local at one cell and respects gauge conjugation and
   the path-order permutation action. The complex spin reflection lift
   preserves the source charge matrix. No reality condition absent from the
   source is inserted.

4. Each adjacent path-order exchange uses one plaquette in the centered cell.
   Six exchanges and the factor two for the adjoint transport give the
   `12 delta` bound. The exact variance subtraction gives
   `0 <= I-Qbar Qbar^dagger <= 144 delta^2 I`. On the established spectral
   interval `[1/81,1]`, the scalar bound for the square root gives the coefficient
   `144*9/10 = 648/5`. Multiplication by the coisometry preserves the relevant
   operator norm. These steps justify the displayed polar-correction estimate;
   they do not establish a many-scale analytic activity norm.

5. Berezin translation proves the unchanged Gaussian-kernel normalizer for
   every gauge field and arbitrary original fine-field sources, including
   source coefficients surviving a zero vacuum Pfaffian. The revised note
   correctly distinguishes this from the auxiliary retained-source family:

   ```text
   integral dchi K_Q = 1,
   integral dchi chi K_Q = Q lambda / sqrt(3).
   ```

   The second identity demonstrates that changing `Q` changes retained-source
   coefficients. The author corrected section 3 at this review's request and
   explicitly separated normalization from covariance of the complete source
   dictionary. The old and new retained-source generating functions are not
   identified.

## Executed finite check

From the repository root:

```sh
python3 -I -B n1/research/october_rg_inheritance_audit_20261125/symmetry/verify_symmetry.py --output /workspace/scratch/0ad922780f4c/lean-audit-runtime/symmetry_review_replay.json
```

Exit status: zero. Output: `PASS`, raw dimension 68, thermal dimension 6,
hypercubic dimension 4, common-tag connected correlation `1/4`, and centered
Gram bounds `1/81` and `1`. The generated JSON matched the committed
certificate byte-for-byte. This is a separate execution of the author's
verifier, accompanied by the mathematical argument checks above; it is not
an independently implemented second symmetry algorithm.

## Unresolved integration obligations

The construction supplies a single-step symmetric **fermion** block. It does
not supply a compatible normalized gauge block for the same retained geometry,
the complete `Moves` and `Projects` hypotheses of the October isotropy theorem,
the signed physical calibration positivity, a critical gluino mass trajectory,
or the complete next-scale Majorana input estimates. Changing the auxiliary
block requires re-establishing the retained-source dictionary and the bounds
for the actual joint output. The old 68-channel family cannot be replaced in
the existing iteration merely on the strength of the finite invariant count.
