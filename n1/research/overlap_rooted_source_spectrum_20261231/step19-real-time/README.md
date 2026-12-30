# Step19: actual strongly continuous unitary time group on the same OS Hilbert

Native Dot, no Codex or remote writes. Extends exact step19-spectral-flow
and step19-generator (both pinned by SHA256SUMS) and therefore adopted
#2107 / #2091 canonical completed Gram and the actual nonnegative
selfadjoint H already proved. All original physical source and actual
Gram/translation assumptions remain.

Let R=(I+H)^−1, bounded selfadjoint with spectrum in [0,1], injective and
dense range (the actual H domain). For real t, use only the weighted
complex CFC profile F_t(z)=z exp(i t (Re(z)^−1−1)); the complex spectrum
of R consists of real points in [0,1]. The zero value at z=0 is exactly
zero and continuity there follows from |F_t(z)|=|z|, uniformly in t.
No discontinuous naked phase is ever passed to the CFC. No Borel spectral
calculus, positive spectral gap or Stone group assumed.

1. WeightedPhase: exact CFC group precursor X_t=F_t(R). X_0=R,
   X_s X_t=R X_(s+t), X_t commutes with R, X_t* X_t=R² and
   ||X_t y||=||Ry||. Positive and negative real times use same formula.
2. RealTimeGroup: define U_t(Ry)=X_t y and extend by continuous linear
   norm-controlled extension (Mathlib LinearMap.extendOfNorm) to dense
   range completion. Norm equality extends by density; group law checked
   on dense ran R², not an independent Hilbert. U_0=I,U_−t U_t=I,
   U_t*=U_−t, actual Mathlib unitary membership. Joint continuity of the
   R-weighted phase on compact real spectrum yields norm-continuity of
   X_t; then U_t is strongly continuous on all vectors via uniform
   isometry and dense range approximation. U_t commutes with R, original
   Euclidean E(s) and original transverse group, using exact prior
   resolvent graph and generator covariance. All times t∈ℝ.

The group is constructed as the exact weighted CFC extension of R.
This packet does not yet formalize that its infinitesimal generator is
+iH on exactly dom H, nor the Minkowski field continuation, joint
energy-momentum spectral measure, forward cone, SUSY charge, Lorentz
boosts, or Step19 closure. Subsequent derivative/FTC proof must be a
separate packet. No claim of operator-norm continuity of U_t, since the
unbounded H may have spectrum with R arbitrarily close to zero.

Lean 4.32.0 and Mathlib pin 81a5d257c8e410db227a6665ed08f64fea08e997 as in
spectral-flow README. No extra library modules compiled beyond that
packet. Other exact owner/donor pins inherited (same #1639 Step19(a),
same #2018 directional conditional results; no new unpinned sources).
