# Original SectorFreeLimit exact native Schwartz-profile receiver — 8 strict reports

Independent source in t06-uv20/quarter2133:
OriginalSectorLaplaceProfile.lean SHA256 4cafa180f409a2331fee7cef0390c99f493da9f89392f82c880d526fe6dd4464.
original-sector-laplace-profile-replay.log SHA256 f4d6f24bb57889a8874ca3b006b5bd4de3a3f8b1e20d492b1b1d93e76f9f04ed.
OriginalSectorLaplaceProfile.olean SHA256 2f6945db4d7a5348b6aeca4679703b1b238d3d541c83fe39ec1498f039411ae9.
Exact pinned Lean4.32 Mathlib, command as prior quarter donors: LEAN_NUM_THREADS=1, -DwarningAsError=true --trust=0, timeout120, EXIT0, no warnings. Eight reports all [propext, Classical.choice, Quot.sound]:
OriginalQuarter.rtProfile_fourier
OriginalQuarter.rtProfile_zeroMean
OriginalQuarter.scaleRT_exact
OriginalQuarter.scaleRT_zeroMean
OriginalQuarter.physical_laplace_cutoff
OriginalQuarter.scaleRT_fourier
OriginalQuarter.exact_sector_profile
OriginalQuarter.exact_sector_profile_positive.
Actual 4D EuclideanSpace/LatticeGap Test4. Inverse Fourier on Schwartz, integral zero iff value at origin in supplied direction, exact dilation with factor r^4 from Haar normed-space scaling and dim4, h(r x)=g x, ∫h=0, fixed cutoff on positive spectral energy. Final exact physical positive Fourier phase of old U(t,x)=exp i(tH−xP) uses Mathlib negative forward Fourier evaluated at −p for p=(E,−P)/(2π), explicit final theorem. One fixed g works for all scales from actual supplied Schwartz extension F. This is native profile arithmetic/functional receiver, not proof of the analytic Laplace extension or all-sector variance. Mathematical source note20:47:04 exact direct extension, arbitrary-D Euclidean average, actual CanonicalSize, variance and countable diagonal independently B7 narrow accepted. No upstream4.19 replay or score claimed.
