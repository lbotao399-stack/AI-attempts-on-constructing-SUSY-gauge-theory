# Generating the selected word space from fitted seed measurements

This Lean 4.32 packet addresses the spanning and low-dimensional hypotheses in [Schedule generation](../overlap_adjoint_20261205/overlap_schedule_generation_dec26.md#1-statement) and [its separated-word implementation](../target_generation_words_20270102/README.md). The measured labels are the twenty-six actual targets, together with a graded choice $G_i$ of additional bare inputs. The integer $i$ indexes twice the dimension in the application. It is assigned by the field construction, independently of the length of a bare monomial.

## What has to be measured?

* [coverage_iff](TargetGenerationSeeds/Coverage.lean) reduces the differential span test on the whole selected quotient to undifferentiated seed columns. [reduced](TargetGenerationSeeds/Centered.lean) gives the actual target rows and the complementary part of the ordered bare monomials. [testing](TargetGenerationSeeds/Visible.lean) allows removal of eventually vanishing columns on the original grids.
* [fits](TargetGenerationSeeds/Offered.lean) allows every complementary column its own finite list of representatives and coefficient bound. Coefficients can change with the period and cutoff. The [compactness argument](TargetGenerationSeeds/Outer.lean) gives one limiting relation per column, simultaneously valid for all separated insertions.
* [generate_first](TargetGenerationSeeds/Compression.lean) uses a measurement on the fitted array to supply the original scalar approximation on the differentiated array. The [rank bound](TargetGenerationSeeds/LowRank.lean) is $26+\dim\operatorname{span}\bigcup_{i<10}G_i$. This is an upper bound. A four-dimensional additional low span would suffice for a bound of thirty.
* [selected](TargetGenerationSeeds/Readout.lean) fills the finite and approximation fields in the original [Readings](../target_bare_differences_20270102/TargetBareDifferences/Readings.lean) and supplies `LimitData` when the remaining physical hypotheses hold. [consequences](TargetGenerationSeeds/Root.lean) adds the momentum test only for the subsequent passage to word laws and nullity.

## Scope

The proof preserves the original field space, exterior words and ordered limits. It does not assume that the twenty-six targets alone span the chosen fields. To apply the result one still needs the actual arrays and fits, their comparison and reference identities, the common schedule estimate on the selected measurements, and the physical inputs to the final reconstruction. No construction score is changed.

[Proof and quantifiers](PROOF.md) · [Lean entry](TargetGenerationSeeds/Root.lean) · [Joint queries](CheckGenerationSeeds.lean) · [Verification](RECEIPT.md)
