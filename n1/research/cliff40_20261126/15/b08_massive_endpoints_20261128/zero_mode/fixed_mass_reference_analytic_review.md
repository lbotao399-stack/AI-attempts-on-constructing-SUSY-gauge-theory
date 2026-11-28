# Distinct internal AI review of the complete fixed-mass reference limits

Human operator: Li Botao. Reviewer: ChatGPT, GPT-6 Astra Pro,
`/root/acceptance_audit`. Author reviewed: `/root/tuning_analysis`.
27 November 2026, America/Los_Angeles. Exact repository input:
`47c86c54fef029f2fd68d024d02c39a605bd7459`.

## Decision and scope of independence

The reviewed theorem is accepted at its stated **ordered-reference** scope:
the six complete massive current limits, the first nonzero determinant and
mass-numerator limits, the original quotient limit, vanishing limiting mixing,
and both fixed endpoint margins for sufficiently large admitted periods.
It does not prove the actual positive-coupling endpoint signs or mass tuning.
No existing atomic gate receives additional credit.

This is a distinct-author internal AI review, not external human refereeing
or formal verification. During collaboration the reviewer communicated the
existing complete source table and a cross-check of its leading trace
structure. The reviewer separately authored the finite-period spatial-zero
determinant floor. The fixed-mass theorem reviewed here does not rely on that
floor; its full determinant limit is derived directly. This document does
not independently approve the reviewer's own floor theorem, whose review
belongs to `/root/independent_science`.

## Analytic checks performed

1. **Same original reference and sources.** The compact-root input defines
   the reference by first dividing the six complete current amplitudes by
   `g^2`, then taking the fixed-period weak-coupling limit. The new proof uses
   its entire curvature matrix and inverse spinor matrix. The harmonic plus
   nonconstant spatial-zero covariance remains exactly `-2,+1` on electric
   and magnetic planes. The calculation is not identified with the actual
   law at a coupling proportional to `1/log N`.

2. **Whole-zone massive minimum for both signs.** Multiplication of the
   exact Wilson dispersion gives

   \[
   \begin{aligned}
   &2b(1+m)[\cosh\omega_f-\cosh|\log(1+m)|]\\
   &=[(1+m)^2+2(1+m)-1]w
      +2(1+m)\sum_{i<j}w_iw_j.
   \end{aligned}
   \]

   The coefficient of `w` is at least `13426561/6718464` in the whole
   original cap. Each `w_i` is nonnegative. Thus the full Brillouin zone,
   including the spatial doublers, has the required positive frequency
   floor. The proof uses a full-zone identity rather than a low-momentum
   expansion in this domination step.

3. **Massive temporal limit.** The two exact antiperiodic images have the
   original relative scalar and spatial-spinor signs. For each fixed spatial
   label the frequency difference from `|log(1+m)|`, multiplied by `N`,
   tends to zero. The displayed bound follows from the exact identity and
   `1-cos(x_j/N)<=x_j^2/(2N^2)`. The backward image is retained until its
   exponential bound proves it vanishes after the chosen scaling. The
   denominator remains positive uniformly on each compact punctured mass
   interval. The limiting matrix is evaluated from the full inverse; no
   finite-regulator fermion space is changed.

4. **Whole spatial sum.** The imported original clover bound controls every
   entry of `N X` by a polynomial in `1+|x|` times an exponentially decaying
   function. The massive frequency floor bounds the complete scaled fermion
   inverse on the whole centered grid. The product is summable, also at both
   neighboring times. This establishes dominated convergence after extending
   finite grid summands by zero. The separate complete spatial-zero entry
   remains present. Constants can be chosen uniformly on a compact subset
   of the punctured mass cap, as claimed; no uniformity across zero mass is
   used.

5. **Full spinor contractions and centered difference.** Independently
   comparing the draft tables to the existing exact six-plane table gives
   the same complete readouts. The finite electric–magnetic cross terms
   are retained before their limiting contraction vanishes. Each neighboring
   time contributes its full opposite frequency factor, so the exact
   centered multiplier is `-sinh(|log(1+m)|)`, not a continuous-time
   derivative. The constants `-6 sgn(m)` and `18` from the complete zero
   mode agree with the input's direct two-image formulas.

6. **First nonzero original products.** The two factors of every determinant
   and numerator product are the independently integrated original current
   amplitudes. The limiting determinant is

   \[
   \sinh(|\log(1+m)|)
   \left(12+12\sum_xq^2G\right)
   \left(12+24\sum_xq^2G\right)>0.
   \]

   The limiting mass numerator equals this expression multiplied by
   `sgn(m)sinh(|log(1+m)|)`. The mixing numerator cancels exactly.
   Therefore quotient passage is justified by a proved nonzero leading
   determinant rather than assumed from componentwise smallness.

7. **Endpoint arithmetic and quantifiers.** The limits at the original
   endpoints are `5185/13442112` and `-5183/13431744`. Their stated half
   margins follow for all sufficiently large admitted periods by convergence.
   The proof supplies no explicit numerical period threshold, and the
   manuscript says so. All claims retain the ordered reference limit;
   the physical relative comparison and regularity at an actual numerator
   crossing remain open.

## Reproduction and novelty

Command actually executed on the final verifier/certificate pair:

```sh
python3 -I -B /workspace/scratch/b6160f8cb825/tuning-analysis/verify_fixed_mass_reference_endpoints.py --check
```

Result: **11 grouped exact scientific checks and one separate provenance
group passed.** The source-pin group is not counted as scientific proof.
The program checks full Clifford contractions and temporal identities,
the entire spatial dispersion polynomial, exact endpoint fractions, and
the determinant/numerator algebra. Its auxiliary finite temporal block is
explicitly identified and is not the physical four-dimensional integral.

The prior `constructed_reference_mass_chart.md` already had the exact scalar
`((1+m)-(1+m)^(-1))/2` in its cancellation identity, but its effective
quotient estimates were restricted to `|m|<=2/N`. The present full-signal
fixed-mass limits and nonzero leading determinant are additional results.
The concurrent `tuning_existence40p45/scope/fixed_coupling_tuning_strategy.md`
discusses admissible fixed coupling constants and the old comparison loss;
it does not contain this fixed-mass theorem in the inspected snapshot.

The immutable inputs, reviewed proof and verifier hashes are recorded in
the adjacent review snapshot. Changes to those files after this review
need a corresponding update before this review is attributed to them.
