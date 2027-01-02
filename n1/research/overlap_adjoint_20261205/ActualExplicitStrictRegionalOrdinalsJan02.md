Strict replay receipt for the exact original regional ordinal recursion.

Lean 4.32.0, mathlib 4.32 dependency environment, singleton CPU6.
Exit 0. Three lint warnings (one unused simp argument, two unnecessary
simpa); no emitted error, no sorryAx. All nine printed theorem axiom
sets consist only of [propext, Quot.sound]. See adjacent replay log.

The original ordinalRows definition and erasure statement are unchanged.
Additional theorems prove complete ordinal label lists are nodup,
hence the Fin selected row index is determined by that label list;
each ordinal is valid for its actual original row (Forall₂) with the
same number of regions; conversely every complete valid ordered region
ordinal list appears in the literal original product and reconstructs
a genuine selected Fin row. This handles distinct equal or empty
numerical word entries without identifying them. Actual native typed
adoption to the original physical Lw is in the separate source-only
ActualExplicitOriginalRegionOrdinalJan02 candidate.

1b464a7b705ddf8faf75e33081b20f22720d53a957666cfce1b30153ad9c8fc1  ActualExplicitStrictRegionalOrdinalsJan02.lean
bfb8e566864436a064e4a6531a8986a2f94239ad57887f8e9f69b89a42313a8e  ActualExplicitStrictRegionalOrdinalsJan02.log
