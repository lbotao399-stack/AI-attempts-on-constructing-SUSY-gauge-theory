Strict replay receipt for the exact original regional ordinal recursion.

Lean 4.32.0, mathlib 4.32 dependency environment, singleton CPU6.
Exit 0. Three lint warnings (one unused simp argument, two unnecessary
simpa); no emitted error, no sorryAx. Nine existing theorem axiom
sets and the new ordinal singleton count use only [propext, Quot.sound].
The new original singleton recursion count uses [propext] alone.
All eleven reports are in adjacent replay log. This is not a
warningAsError run.

The original ordinalRows definition and erasure statement are unchanged.
Additional theorems prove complete ordinal label lists are nodup,
hence the Fin selected row index is determined by that label list;
each ordinal is valid for its actual original row (Forall₂) with the
same number of regions; conversely every complete valid ordered region
ordinal list appears in the literal original product and reconstructs
a genuine selected Fin row. This handles distinct equal or empty
numerical word entries without identifying them. Once one actual
word is retained per region, the original and ordinal recursion each
have precisely one row (including no regions). Actual native typed
adoption to the original physical Lw is in the separate source-only
ActualExplicitOriginalRegionOrdinalJan02 candidate.

27a314cdb6074c5202e63cfd77e0f5686d0cf3211d7fd3e73f95a76b130b864a  ActualExplicitStrictRegionalOrdinalsJan02.lean
7a566dc3e9fdbaeeb950af73f3f4876beba92b693382229b778a92a24586cc0e  ActualExplicitStrictRegionalOrdinalsJan02.log
