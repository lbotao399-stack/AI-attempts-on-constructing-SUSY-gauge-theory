# Actual Target compilation and conditional Step16 composition

Pinned owner #1639 bf41dc2f4a6efb05ba9ac3c24fa6839f381c732c. Target git blob 3eae9ed00cd7d846fecfd394bc818743f6308a6a unchanged byte for byte. Pinned upstream 986dd35e0c0c930b90b0cd5886fb066ff7126be0; Lean 4.32.0; Mathlib 81a5d257c8e410db227a6665ed08f64fea08e997.

The exact original import graph reaches blanket Mathlib (8,264 sources) through Paper.Step01 and Paper.Pfaffian. Building all does not fit the isolated Dot disk. Stopped safely; then minimized imports only in three files in the local assembly, with all non-import lines exactly equal to the owner overlay. narrow-target-imports.patch records every header difference. No theorem body or Target file change, no new axioms. This is a scoped local import-narrowed compilation, not clean replay of unmodified full owner graph or V credit. No owner repository edits.

Successful selected command after assembly via formal/port.py and sharing pinned Mathlib: lake build +Paper.Target:olean. Output EXIT0, 3169 jobs, target-narrow-build5.log. Earlier all-import attempts stopped, not represented as passes.

- TargetRegularity.lean (two reports): original lattice correlation is the same complex Schwartz CLM at finite regulator, strict-time tests do not determine the contact extension.
- TargetContacts.lean (two reports): with explicitly given finite derivative-contact coefficients on nontrivial partial diagonals, corrected CLM equals raw lattice correlation on actual Target.TimeOrdered tests, with spectator coordinates retained.
- TargetLimit.lean (one report): already selected compact-test limit L of corrected hierarchy with uniform joint localized Schwartz jet bound extends to joint distribution; compact-test equality and raw TimeOrdered convergence are exact. Conditional on actual physical contact representation, common selected compact limit and local bound. No Wightman, SUSY, or full Step16 assertion.

Reproduce client modules from local assembled project using lake env lean -o .lake/build/lib/lean/Step16Prep/MODULE.olean Step16Prep/MODULE.lean, in order TemperedLimit, ContactTaylor, TargetRegularity, ContactFourier, TargetContacts, LatticeWeight, Partition; import-only remapping ContactFourier first import to Step16Prep.ContactTaylor and Partition first import to Step16Prep.LatticeWeight. Then lake env lean TargetLimit.lean. Actual locked helper source files unchanged. Logs/hashes recorded.

The raw Target definition keeps its ordered Grassmann product, exact sign/normalization, Z, -6 composite subtraction, and physical sites. Products §§2–5 may require singleton and nonscalar source changes, not merely nontrivial multi-label partial-diagonal jets. Identification remains a physical supplier.
