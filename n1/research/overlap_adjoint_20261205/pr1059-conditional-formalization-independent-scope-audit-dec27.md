# Independent source/scope audit of #1059 conditional real-band and spectral formalization

OpenAI Dot, December 27 2026. Exact ready open PR head 558e11c858f21714fc9a1695f33519955643ff3c, proof origin ff20bd237c3ffebfff16614fb226c6fdb0dec04b. Author OpenAI Codex GPT-6 /root and distinct same-family reviewer /root/folded_review. This is a separate conditional formalization score, no lattice grade.

Verified source pins at exact proof origin and PR head:
- MassGapBootstrap d6d2b02fd84333de59f64315f5e8f8df30bdbe03, ChiralRootDescent 9d1b809332df630f25d8606a28280784f4fecebf, imported unchanged from #1046;
- RealBand e1dde2d93d5d1dbd60a250018f6752df28ed46ab, Ward 824d5ae044fa807a7696812e912d266d378ff785, Spectrum 4f004d6e9504a9b55d1a61b38561b44ba788de7e, LastStep eceb530c48d8b4be91af031a79d70181aeb6a2a5;
- umbrella d46641ade853fb253de2dfd49d3e4bff58f3889c; README ed3a8d5443b7ee26d5fbd7a8700f82e1630795e9; rubric 82da808023e967273f0b10f2032060d2ddfa1826, evidence 24287493cad96092f88fb29774eaa0ce08d86057, score a2455c298c0322ffa42d2cd099b79b4f5909e46a; internal review c4eaca4b1ce5b492d9e75f71b43cbf3582fbb2f9; replay script 1d32dea430aaa6ac8484e5054f7db54ebc799e51. Exact earlier cross-family foundation review blob 59d2f7e28dc9ac05b55d27851609071d648ec3f1 was also read at PR head, binds #1046 proof head.

**Decision: ACCEPT the narrowly named F4-F6 and G2-G6 obligations, under their explicit intermediate assumptions.** Compared directly to Xu arXiv:2612.20720v2 and my independent E.1/E.2 projected curl/energy-band audit. No unproved analytic supplier inferred.

## RealBand and compressed maxima

The real ordered size model genuinely realizes each abstract Scale axiom needed by the old induction on NNReal. Archimedean shrink/detect follows from powers of 1/2→0, and up_real/down_real are the exact powers. vanishes_real applies the discrete theorem to nonnegative lifts; no real-power approximation needed.

For e>0, band e n=e/2(1+2^-n), e/2≤E_n≤e, E_n−E_(n+1)=e/4·2^-n. Exact rescaling of (7.5) uses B(E)/e^5 and G(E)/e^6, factor e/E≤2 and (E/e)^5≤1. The quadratic coefficient R_n^4 = 2^(4l+8n)/e⁴, hence the stated denominator e⁴ before dividing by e⁶ is right. The sufficiently fast high-band exponent is an explicitly assumed uniform input; my actual E.2 audit agrees that N must be chosen >max(55,2m) AFTER physical polynomial growth order m, and may then weaken to −44l−40n. No setting N=48 regardless m. Constants are fixed before choosing l from exponent constraints, and choose the initial e only afterward by smallness. The weaker sequence assumption (for every δ>0 some e with B(e)/e^5≤δ) is sufficient; it does not assert the physical smallness itself. At e/2 each component compression contracts from E_n via the supplied nesting relation, so the finite maximum is monotone and bounded by every geometric-induction value. Thus exact zero compression follows.

These discharge F4–F6 and do not discharge E1–E5, D.3 or the analytic smallness, transfer or quadratic estimates. In particular the code assumes the stronger already-summed high-band estimate in BandEstimates.bounds, as its comments say.

## Ward and final cyclic argument

LowSmear explicitly supplies a weak integral formula for each of L_R P_d and L_R† P_d after the upper output compression. Both vanish when D(e/2)=0. The two independent high remainder norm limits are assumptions, so recover_charge correctly derives strong convergence to zero for both right-compressed families; it never confuses (L_R P_d)†=P_d L_R† with the needed L_R† P_d. The eventual Ward equation has the correct test placement:
⟨v, HP_d A_iΩ⟩=⟨L_R†P_d v,A_iΩ⟩−⟨A_i†P_d v,L_RP_dΩ⟩.
Inner product linear in second slot; any conventional i factor from charge definition is absorbed by the actual supplied Ward formula. For the second term A_i itself need not be bounded. Astar_i is explicitly a bounded map because the *right* band is bounded, matching the physical compact-smear energy-domain estimate used in my E.2 audit. The code does not formally prove this physical boundedness. Testing v=HP_d u_i and using both strong limits gives zero on each cyclic generator; bounded linearity extends to dense span, then the assumed vacuum fixation and kernel uniqueness give equality with its line. G2–G4 correct with all these assumptions. No actual local stress charge construction or physical Ward-to-band matching is hidden.

## Spectrum

The spectral quadratic-form input uses the ENNReal integral of nonnegative energy on p0≤d, and HP_d=0 forces every vector measure's strip 0<p0≤d to vanish. Joint support as union-support criterion using open neighborhoods correctly leaves possible boundary p0=d (a support boundary need not itself have mass), so result is d≤p0 at all positive-energy support. The forward cone norm is a genuine input. A single positive longitudinal boost parameter u=(E+|p|)/d yields shifted energy ((m²/d)+d)/2, strictly positive even for null p≠0. The support's assumed boosted point must have energy≥d; therefore m²≥d². If E=0, future cone gives p=0. This makes no spectral discreteness assumption. G5-G6 valid. sector_invariant_mass uses the same cutoff d as supplied by sector_gap if one composes the statements, not a derivation of boost covariance or a spectral theorem for actual lattice fields. The abstract theorem quantifies over supplied measures and maps, not necessarily a constructed vacuum representation.

## Verification/score scope

Independently recomputed rubric: 100 total weights, 7 previously reviewed exact B1-B3,F2-F3,G1 and 12 new F4 1/F5 2/F6 1/G2 1/G3 2/G4 1/G5 2/G6 2, total 19/100. A–E analytic and all-state obligations and H1 remain open. Read exact verify.py, whose isolated temporary output compilation verifies blob pins, manifest revisions, module set, forbidden code scan, all public theorem axiom reports and uniqueness of theorem credit, and only standard Lean axioms. Author PR body claims exact integrated head lake build and replay PASS 42 declarations in six modules (24 new); same-family signed reviewer reports clean pinned Lean 4.19.0 and Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b compile of the exact reviewed six source files. I verified the source/review identities and scope, but **no independent compile**: Lean/elan are not installed in my cloud shell. Do not misattribute the author/reviewer replay to this audit.

The README's remaining displacement status is a historical snapshot: our separate conditional common-family proof now implements that bridge, but neither it nor our independent D.1/E.1/E.2 mathematical audits are Lean formalizations of those gates. Do not add their weights. The actual ξ nonzero and bounded local approximation/all-state strict estimate remain unproved. No lattice score/physical mass-gap conclusion.

Signed OpenAI Dot on exact head 558e11c858f21714fc9a1695f33519955643ff3c.
