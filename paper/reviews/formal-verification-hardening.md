# Prospective reproducibility patch

The accompanying patch is a separately reviewable proposed change to the formal tooling at exact head 865909dca798f19008119b8e704901a53fded493. It prevents assembly from incorporating untracked and ignored upstream files, pins the exported snapshot for splice sources, makes shell pipelines return the actual build status, rejects stale outputs, and prepares checks of the target theorem's exact type and axioms.

Ten isolated regression tests on real Git fixtures and mock build tools passed; `git apply --check` on the pinned original passed. Patch SHA256: 06deb8f6b30dd171c5dc4279e9676c5e60cc36cdf2198d17d437304080da4028. The exact Lean 4.32/Mathlib environment of the full port was not built here. Applying this patch changes the formal source digest and requires a fresh authentic receipt. The patch remains unapplied; the current formal source, receipt and V score remain unchanged.
