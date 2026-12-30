# Independent scoped review of the first proof wave

Reviewer: native GPT-6 Astra subagent (same model family as the Dot, independent technical review, not human or cross-family). Report delivered to parent after source inspection. This transcription preserves the review findings, not a new review or a full Step16 acceptance.

Exact files examined:
- joint/LatticeWeight.lean SHA256 2a5bb93c975df86bdb5116d9e8a12bca7e1d258ea87f6ab9e355c0beab43d4e4
- contact/ContactTaylor.lean SHA256 84b3800abae47d01e6abe42bb568d8577cf4ed0ac64455d74cac07cb57c26039
- contact/CoverRemainder.lean SHA256 ba53d5af2eb436b5543e7b1e4bb92d300b0be8a1c9bea137d79ddad5c050ea4a
- parent TemperedLimit.lean; pin at replay.
- Original Products blob 6e9b4c707fe61b3e652d119cd70eb058fc749b41 and Limits blob 6cb1cb6755310124994ad9b99596bf95b2c66336.

Scoped PASS. Reviewed exact exponent relation m=p(D+1+ceil Delta), d=4p, r=m+d+2; the shell majorant (2r+1)^d/(1+r)^(d+2) <= 2^d/(1+r)^2; scalar rate M^4 M^(w-4+.05)(b²/M)^(w+1) = M^(-.95)b^(2(w+1)), growth gives -.90; comparison omega factor yields common exponent -17/20 and finite tails. No sign error, positivity change, or vacuous key physical premise found. Limit order correct: local cutoff/volume limits before global Schwartz extension. Full previous root compile receipts have only standard axioms.

Crucial caveats: finiteEval_fourier_bound and finiteEval_partition_bound are point evaluation only. Nonzero derivative contacts cannot be represented by fixed site weights. For a finite set including zero choose a smooth bump supported near zero and equal to one there, multiplied by t. All finite point evaluations vanish but the first derivative at zero is one. Thus later derivative Fourier exchange must use derivative topology or a more general continuous linear functional, never this finite point-evaluation helper alone. ContactTaylor full-list locality is valid for a selected subset but not yet embedded partial diagonals or nilpotent exponential. Single delta ambiguity only tests TimeOrdered/Schwartz topology, not all physical symmetries, not a counterexample to the physical model. postLimit_compact_agrees may formally use a bottom filter; an actual selected nontrivial sequence must use atTop or another proper filter. The eventual uniform bound helper is stronger than compact-to-global source.

Follow-up ContactFourier and Partition are separate, not covered by this first-wave review. A complete Step16 result still needs exact physical estimates and source linkage.
