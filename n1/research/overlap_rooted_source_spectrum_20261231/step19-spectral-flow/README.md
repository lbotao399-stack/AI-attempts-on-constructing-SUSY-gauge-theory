# Step19: exact bounded functional calculus of the reconstructed OS energy

Native Dot; no Codex, no remote writes, no score change. Extends the exact
same canonical OS Hilbert carrier and the already kernel-checked unbounded
selfadjoint generator H in ../step19-generator, not an assumed independent
spectral representation or finite-dimensional replacement.

## Result and dependency

- Adopted #2107 (exact #2091), tree 03a2cf4512624b9571ad0db6f987c4902a4b70d7,
  e1e06627838b85e67d819b6d6e2f9fe128b87f83; main merge
  01a6a06991cdd06a54de250f7fea00e4fda47581.
- The exact generator package SHA256SUMS is checked by replay. In particular
  GeneratorDomain 4ace69853c4f6e8704d67efedc0385743035060922d41ce8fbeab850a0cc28db,
  SelfAdjointGenerator dcf67a59be60134b9f4bfa064bc62ba8cf52e29b8a026430faa877a7e8a479e2.
- Live owner #1639 pinned f47e06da7d664de3d56de25e3818814b3c7faccb,
  paper/main.tex blob 860dfdac0be622c520ea61063cb178e7ee117427, Step19(a);
  relevant exact physical-source and prior donor pins in generator README.
  #2018 bc16f7abbce8c20756d587156405f5a2a6a8928b is conditional on actual
  QuantumTheory+IsWightman; this packet does not postulate that or borrow a
  claimed forward cone. Main donor overlap_spectrum_condition_20261230 and
  reconstruction_leaves_20261230 at 81802336ff39a567901c59a19f42c37f84209a6f
  are Lean4.19 conditional reconstruction leaves, not imports for this
  actual 4.32 same-hierarchy bounded spectral construction.
- Mathlib exact pin 81a5d257c8e410db227a6665ed08f64fea08e997, Lean 4.32.0.
  Existing CFC and rpow objects are reused; six missing unmodified library
  leaves are built in dependency order in a small local overlay (sources
  pinned in MATHLIB_SHA256SUMS, no full Mathlib rebuild). The overlay
  inherits the two cached LinearPMap leaves already prepared by the
  generator packet. No Mathlib source or generated olean is part of the
  payload. The helper closure.py is a provenance diagnostic; replay uses
  the explicit deps.txt list.

## Three exact modules

1. SpectralPower: for the actual bounded positive selfadjoint contractions
   E(t) on reconstructed S.H, show E(t)=E(1)^t, actual Mathlib continuous
   functional calculus. Positive n-th roots are identified via CFC positive
   real powers (not inverse E(1)). Positive rational t is exact; arbitrary
   t>0 follows by rational approximation and norm continuity of the compact
   real spectrum profile x↦x^t. t=0 follows from E(0)=I; no assertion of
   operator-norm continuity as t→0. The spectrum of E(t) lies in [0,1].
2. SpectralProfiles: r(x)=(1−log x)^−1 for x>0, r(0)=0; f_t(r)=
   exp(t(1−r^−1)) for r>0 and f_t(0)=0. For t>0 both have continuous
   endpoint extensions on [0,1], and f_t(r(x))=x^t. Exact interval
   integral ∫_(0,1] exp(−t)x^t dt = r(x)(1−exp(−1)x)
   accounts separately for spectral x=0; no illegal log at 0.
3. ActualResolvent: use genuine Mathlib cfc_setIntegral on (0,1] (the joint
   scalar profile need not be continuous at (x,t)=(0,0)) and commute
   continuous evaluation with the Bochner integral to identify the
   original *vector* orbit average A. Obtain R B=A where
   B=I−exp(−1)E(1) was proved invertible, R=cfc r(E(1)).
   The exact graph is two-sided: for every y there exists x in the
   generator's actual domain with x=Ry and Hx+x=y;
   R(Hx+x)=x for all domain vectors. Thus R=(H+I)^−1 on exactly the
   previously constructed H, injective, dense range = dom H, spectrum
   contained in [0,1]. Finally heat_resolvent proves, for all actual
   t>0, E(t)=cfc f_t(R), not merely an assumed heat-equation solution
   on an independent carrier.

All original compact-source correction/PSD/normalization/translation/orbit
premises remain unchanged. No physical source existence, real-time unitary
group, joint energy-momentum spectral measure, Minkowski P0 identification,
forward cone, Poincare boosts, OS analytic continuation, or Step19 closure
claimed here. Subsequent real-time work must be separate from this lock.

Replay command: bash replay.sh, with the exact pinned project/cache and
../step19-generator replay already available. Trust=0, warningAsError=true.
Audit includes all new declarations; check_spectral.py is a supplemental
exact scalar/arithmetic test and mutation check, not a substitute for the
infinite-dimensional proofs.
