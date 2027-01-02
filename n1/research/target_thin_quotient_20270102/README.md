# Simultaneous generation from the thin field comparisons

This packet formalizes the deduction of (1) in [Schedule generation §8](../overlap_adjoint_20261205/overlap_schedule_generation_dec26.md#8-proof-of-theorem-1). It starts with finite word identities, the free spanning condition and estimates for individual thin insertions. A single polynomial in lower fields then approximates the desired label in the presence of **all** the prescribed spectators. The approximation rate obtained here is $M_{0,q}^{-9/10}$. The original conclusion needs only $M_{0,q}^{-4/5}$.

## Lean results

* [exact_inf](TargetThinQuotient/Infimum.lean) realizes (24) as the seminorm of a quotient of a finite product with the sup norm. [characterization](TargetThinQuotient/Characterization.lean) describes exactly when the original estimate holds without a coefficient bound on the approximant. The lower span need not be closed.
* [coefficients](TargetThinQuotient/Coefficients.lean), [adjusted](TargetThinQuotient/Spanning.lean) and [recover](TargetThinQuotient/Recover.lean) handle arbitrary finite spanning lists, changes by null columns and the perturbation in (26). The perturbation has no prescribed rate but must tend to zero uniformly in the cells.
* [measuredCell](TargetThinQuotient/Compare.lean) and [measuredLevel](TargetThinQuotient/Grid.lean) use scalar readings of finite words. [quantitative](TargetThinQuotient/Quantitative.lean) obtains an actual approximant from these data and forward positivity. Neither a field operator nor a preselected Hilbert space is an input.
* [input and original_estimate](TargetThinQuotient/WordData.lean) quantify the per-label calculation over the original supports and grades. [to_measurements](TargetThinQuotient/Selected.lean) supplies the polynomial sum estimate on the original two-index array. [generation](TargetThinQuotient/Root.lean) gives the finite subspace, its rank bound and approximation for the fitted choice on that array.

## Scope

The [proof](PROOF.md) gives the correspondence with the analytic argument. The required free coefficients, equation columns, local comparison identities, small volume errors, lift bounds and common lattice realizations remain physical or mathematical inputs. In particular, this deduction does not establish the volume estimate (17), Lemma 5, or a numerical bound of thirty on the number of generators. No scientific score changes.

[Lean audit](CheckThinQuotient.lean) · [Reproduction instructions](RECEIPT.md) · [Source order](MODULES.sha256)
