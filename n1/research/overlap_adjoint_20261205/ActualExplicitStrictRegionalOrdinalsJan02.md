Strict replay receipt for the exact original regional ordinal recursion.

Lean 4.32.0, mathlib 4.32 dependency environment, singleton CPU6.
Exit 0. Three lint warnings (one unused simp argument, two unnecessary
simpa); no emitted error, no sorryAx. All seven printed theorem axiom
sets consist only of [propext, Quot.sound]. See adjacent replay log.

The original ordinalRows definition and erasure statement are unchanged.
Additional theorems prove complete ordinal label lists are nodup,
hence the Fin selected row index is determined by that label list, and
each ordinal is valid for its actual original row (Forall₂) with the
same number of regions. This handles distinct equal or empty numerical
word entries without identifying them. Actual native typed adoption
to the original physical Lw is in the separate source-only
ActualExplicitOriginalRegionOrdinalJan02 candidate.

02ecc776805f4ca85294ad3780e15892df32c802652064690557c9e6dc090138  ActualExplicitStrictRegionalOrdinalsJan02.lean
2d208748e57e5b225878c3d15ce33c80722311ae959e65d2d41778a1797450b8  ActualExplicitStrictRegionalOrdinalsJan02.log
