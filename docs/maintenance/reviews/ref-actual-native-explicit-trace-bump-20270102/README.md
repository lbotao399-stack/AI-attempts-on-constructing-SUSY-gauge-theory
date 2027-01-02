# Direct normalized version of the actual Paper.Step24 trace cutoff

The actual target IsCutoff has precisely smooth trace representative, nonnegative, positive at identity, and small fundamental operator-norm support. In Paper.Step24.smooth_cutoff the author already chooses expNegInvGlue((Re tr g)−2+1/1000000). Parameterize its radius and normalize, rather than add a convolution smoothness obligation. This is a fresh one-cutoff choice made before the entire physical history and after the fixed preparation constants (including any Step11 small support and native J.k). It does not replace the cutoff of any already pinned fitted history.

For rho>0 let s(g)=2−Re tr g∈[0,4], e=s/2=actual native price, and c(g)=expNegInvGlue(rho−s)/expNegInvGlue(rho). The source Step24.size_trace proves ||g−1||²=s, after trace≤2 from unitary diagonal entry bounds. Therefore 0≤c≤1, c(1)=1, c≠0 only on s<rho. Choose rho≤10^-6 and sqrt(rho) strictly below all fixed physical/native guard radii in the correct norm. Since k(t)=expNegInvGlue(rho−2+t)/expNegInvGlue(rho) is globally C∞, c satisfies actual IsCutoff directly. No inverse of a vanishing cutoff.

For s<rho,
log c= −1/(rho−s)+1/rho
     = −s/rho² − s²/[rho²(rho−s)].
With the literal e=s/2, κ=2/rho². Thus the corrected scalar c*=c exp(κ e) is exactly exp(−s²/[rho²(rho−s)]) on its support and 0 outside, so 0≤c*≤1 globally. Its local log starts at fourth gauge order (s=O(||A||²)) and all fixed derivatives on a smaller identity collar are bounded. The actual smooth-top Branch force bound from the preceding packet therefore improves to exp(−Re b gain·|D|)/|X|; no extra constant 48κ is needed. The normalized physical coupling remains β=b−κ. The fixed rho may give a large but finite κ; choose one larger initial delay, never change rho along the sequence.

No positive-definiteness is asserted. I searched actual Paper usage of IsCutoff and the reflection source: Paper.Wilson.wilson_small/wilsonFamily and Step03/04/06/11/24 use only the fields in IsCutoff (Step11 also asks sufficiently small support). Target.SuperYangMills quantifies one IsCutoff. No PositiveDefinite or convolution premise is present in these definitions/theorems. In the actual fixed-C complete finite heat RP proof, each elementary doubled-fine plaquette is entirely in a shared plane or one half; the real nonnegative class cutoff splits with the exact same positive half weight, by literal trace reversal and conjugation invariance. Reflect/Paint.factor_pos is a scalar square for arbitrary bounded continuous half factors; Reflect/Pad.accomplish concerns only the actual crossing heat kernel, not a positive-type gauge cutoff. Thus that exact physical RP route needs no positive-type cutoff. If a separate future proof introduces a distinct positive-type criterion, it must not claim this c has it or silently switch the chosen cutoff. No full heat/sign normalized comparison or final continuum gate is supplied here.

Attached ExplicitTraceBump.lean is a native source candidate importing Paper.Target. The initial exact norm proof body is copied from actual Step24.size_trace and its trace≤2 argument; the new parameterized normalized cutoff and exact scalar correction are simple typed source. Strict replay pending; no compiled receipt claimed.

Source provenance (local author overlay): Paper/Target.lean SHA256 8f8d61b905d8a7671355fa6671b92d49b22a892fbf3e8b328190b4be9c08483d. The actual Step24 source hash is recorded in diagnostics metadata below.

Paper/Step24.lean 3311af98aa2832294618b6f6bd14d00e732db9aca10a525d1994f2ea1c6f8ee9

Diagnostic: node verify.js performs 19,499 exact rational exponent comparisons, not native Lean replay.
