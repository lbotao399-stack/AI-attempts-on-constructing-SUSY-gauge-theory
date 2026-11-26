# Independent AI review: actual October prediction alignment

26 November 2026 UTC. Reviewer: ChatGPT, GPT-6 Astra Pro,
`/root/b08_new_scope`; human operator Li Botao.
Author of the reviewed proof: ChatGPT, GPT-6 Astra Pro, `/root`.
This is a separately tasked internal AI mathematical review, not external
human refereeing or formal verification.

**Verdict: accepted at the stated conditional fine-neighborhood scope.**
The proof supplies the actual October all-tag prediction bound, its
normalized independent-noise tail, and an explicit nonempty admission
to the inherited two-step full fermion gap. It does not supply the
fine-neighborhood complement, the full reweighted physical denominator,
or B08's interacting bare trajectory.

## Exact reviewed bytes and independently checked inputs

Reviewed file: `actual_kernel_alignment.md`, from
`/workspace/scratch/c0513c546d32/b08-next-alignment/`.
SHA-256:
`5a0e96c018873aa153932023ae3d408beefe38864c734a7b95c19eb283babcbe`.

The author checker was replayed with

```sh
python3 -I -B verify_actual_kernel_alignment.py
```

It returned `PASS` in check mode, certificate SHA-256
`b55d2c5e7f3ed8563759f4634bcf8a69103409b8a17a0e83d66e94d6c5c99c7c`.
The replay checked 819 path-product fixtures, 2,358 anchored point
inequalities, 90 weighted best-predictor fixtures, all 16 four-bond
masks, the Haar cap identities, and the explicit rational admission
constants. These are finite algebraic checks with the scope stated by
the author; they are not physical-volume or scaling-limit estimates.

I independently fetched the following source files from
`yang-mills-group/YM` at
`b379615f559643d30b49fb2e05e1efb83d755fc8`:

| Source path | Exact Git blob |
|---|---|
| `submissions/openai-20261028/submission/YM/RG/Patch.lean` | `1ba0ee683120d9355e9501b8139a31e8b8b752b8` |
| `submissions/openai-20261028/submission/YM/RG/Block.lean` | `b5b53828c5fb3fe94e1a69a4b0a24625371290ad` |
| `submissions/openai-20261028/submission/YM/Gauge/MatrixGroup.lean` | `9db6c958d7502f354bb0562cec862ac6b7fd2364` |

I also inspected the complete inherited
`n1/research/cliff40_20261126/14/coarse_alignment/coarse_alignment.md`
at PR167 head `4554ba9c48940114ffe0a37a03b298b3ee4cf39b`, Git blob
`be9721c5c36e09b591f08b652e76715d6674fee1`, including its coherent
baseline calculation and perturbation constants. Its science commit
is `a54dff69a2ec245bcd1b545d6e632b6b2b43f5cb`.

## Mathematical audit

1. **Actual frame definitions.** `Patch.score` is the average over both
   patch endpoints and every coordinate order of the source's price.
   Its `minimizing` condition fixes the center frame to the identity.
   `Patch.frame` uses either this minimizer or exactly
   `axial(t,center)^(-1) axial(t,x)`. Thus the proof covers the actual
   two branches and every tag, including zero-likelihood tags. The
   declared `Branches` assumption is retained; neither branch
   uniqueness nor measurability is newly inferred from the estimates.

2. **Anchored variance.** There are `(2R+1)^4` patch points. A path
   between two points has at most `8R` edges. In the flat reference
   frame the source's `via` becomes `k_x k_y^(-1)`, with `k_0=I`.
   For differences of SU(2) matrices the operator norm equals the
   Hilbert–Schmidt norm divided by `sqrt(2)`. The proof correctly uses
   that Hilbert norm for differences from the arithmetic mean.
   The two-point variance identity and the anchor give
   `||k_x-I||^2 <= (1/(2R+1)^4) sum_{y,z}||k_y-k_z||^2`.
   Together with the minimizing score this gives exactly
   `16R(2R+1)^2 epsilon`. The square-root patch-cardinality loss is
   necessary for this argument and is accounted for. The axial
   alternative costs `4R epsilon + 8R epsilon`.

3. **Actual predictor.** `Block.connector` has the written order of
   the two endpoint frames and the straight length-`L` fine path.
   Flatness on the cover identifies its reference with one coarse
   reference link even with nontrivial holonomy and seam crossings.
   `Patch.weight` is nonnegative and sums to one. The best branch
   minimizes the actual weighted price, so comparison with the flat
   reference and two applications of the weighted triangle inequality
   give the factor two in the predictor bound. The other branch is
   an actual connector. The fundamental-to-adjoint factor two is
   the full conjugation estimate on traceless matrices.

4. **Actual normalized noise.** `Block.noise` is the product of the
   original densities `penaltyZ^(-1) exp(-beta penalty price)`.
   At fundamental SU(2), the price is `1-cos(theta)`, and normalized
   Haar radial density is `2 sin(theta)^2/pi`. The cap in equation
   (14) has endpoints zero and one and derivative
   `r^2 sqrt(4-r^2)/pi`. The bad numerator has price at least `r^2/2`;
   the radius-`r/2` denominator cap has price at most `r^2/8`.
   Their difference is `3r^2/8`, with the original denominator retained.

5. **Mask probability.** At fixed fine field and tag, noises are
   independent, with the same bad probability `p` at every bond.
   The exact mask probability therefore remains
   `p^|A| (1-p)^(n-|A|)` after summing the actual likelihoods, because
   those likelihoods sum to one. The statement is explicitly confined
   to the original noise law and independent fine reweightings. The
   proof does not silently transfer it to a joint fermion reweighting
   or an additional conditioned terminal kernel.

6. **Full two-step domain.** With `L=3`,
   `epsilon <= 1/(17856[32R(2R+1)^2+3])` gives predicted adjoint
   error at most `1/4464`. The noise radius `1/8928` contributes another
   `1/4464`. The fine adjoint error is also at most `1/2232`.
   The inherited full joint matrix is therefore within its explicitly
   admitted neighborhood and retains Hermitian part at least `1/72`.
   This uses the centered all-shortest-path maps, their full spinor
   and color content, the original mass cap and thermal sign, and
   both kernel scalar factors. Coisometry is not assumed on the
   perturbed fields.

## Scope retained by the verdict

The all-good noise event has probability `(1-p)^n`, which is not a
volume-uniform lower bound when `p>0`. The proof states this and retains
the bad links for a separate local estimate. Likewise, the fine-field
neighborhood is a hypothesis and not a paid restriction of the physical
integral. The referenced companion repair estimate has not been
reviewed by this document; no assertion about its bounds is included
in this verdict.

The original forest / normalized 81-path Haar-source result authored
by this reviewer is a different supplier. This review does not combine
the two block maps. The present proof makes the October noise-alignment
domain concrete without claiming repeated interacting physical Ward
control or a Wilson score beyond the accepted 40.
