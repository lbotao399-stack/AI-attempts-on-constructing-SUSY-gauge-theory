# Strict canonical insertion finite proof receipt

Lean 4.32.0, x86_64-unknown-linux-gnu, commit 8c9756b28d64dab099da31a4c09229a9e6a2ef35, Release, existing Mathlib 4.32 dependency cache. CPU6 single compiler replay exit code 0. Log retains two nonfatal unused-simp-argument lint warnings. Not a warning-as-error claim.

Source SHA256 139339736060123d973ae3c42755f10842ba3a1cc7c2473079c450b95ea8a56a.
Log SHA256 2222127bc010a763d258044f5b19e358c1a82b68c090086fd30bfe65c258c3fb.

Strict leaf copies literal original insertOpen and actualCanonicalOpen recurrence of OriginalActualCanonicalOpenWord851, with no modified mathematical step. It proves:
- insertData: successful insertion in sorted list yields exact sign (-1)^(number of smaller existing letters), permutation of new list, and strict sortedness.
- canonicalData: successful full canonical word has exact inversion sign and strictly sorted permutation.
- canonicalExists: any collision-free (Nodup) original word has such a sorted result.
- canonicalSignSquare: its sign times itself is one.

Each of four #print axioms reports exactly [propext, Classical.choice, Quot.sound]. First replay failed syntactically; attached second replay is exact successful source. Separate native bridge ActualExplicitNativeBasisCanonicalSignJan02.lean is source-only, not a strict replay of original entire dependency closure. It binds actual canonical basis signs, role-basis cross swaps and component shuffle to same finite recurrence. Exact full original source weighted component assembly still pending; no score claim.
Original donor 39b0ba8f9453e2313e31abbcc16d893910fa1482 n1/research/target_many_fields_20261231/research/OriginalActualCanonicalOpenWord851.lean
