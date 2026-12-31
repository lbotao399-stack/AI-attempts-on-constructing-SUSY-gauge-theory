# Actual uniform nonbare stationary projected metric — strict Lean4.32

Full replay SHA256 39e0cfa70890ad8acf7551d1ca391a18fb9bb23f541f9fb6f201d41aa66bab77; exact source reconstruction is `strict/OriginalActualBarePrincipal432.lean` (SHA f0511e4db8374c18f409e706deabd49a85542cda042502229e9365e8cba494be), remove only lines matching Python multiline regex `^#print axioms[^\n]*\n`, then append verbatim `strict/OriginalActualStationaryFloor432-APPEND.lean` (SHA b84189c76106521203da1e0fde6735d49043f827e405f86255d2cdd29ccb0bad), preserving all LF including terminal LF. Full UTF-8 source 55666 bytes, 53301 JS UTF-16 units. Split only because note capacity, not a different source.

Actual `actualHistoryWeight` nonbare w_s for arbitrary permitted literal variable ratio≥3 odd, order≥1 with order_j≤order_s+(j−s), centered p with |p_mu|≤π and |p|²>0, finite depth k=N−s>0. Exact actual full filter mass and principal positive filter product from prior native sources, exact bare pole v_b principal bound, actual all-alias positive sum with literal l=0. Let c_s=e^{−4(m_s+1)}(2/π)^{4m_s}, b_s=c_s²/π⁴; obtained actual uniform w_s≥b_s/(1+b_s)>0 independent of fine depth and finer ratios. No principal filter, mass, or inverse pole assumption. AP soft exact zero excluded; analytic extension earlier mathematical. Bare endpoint may vanish at doubler and remains protected separate. No nonlinear stationary correction, complete W_hat positivity, or grade claim.

Lean4.32 commit8c9756b28d64 pinned Mathlib81a5d257, exact reconstructed source piped to lean --stdin -t0 -j1 -DwarningAsError=true. Observed replay EXIT0:
```
'OriginalActualFlatGraph.principalFilterFloor_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualFlatGraph.actualPrincipalMomentum_sq' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualFlatGraph.actualPrincipalScaledBare_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualFlatGraph.actualPrincipalA_floor' depends on axioms: [propext, Classical.choice, Quot.sound]
'OriginalActualFlatGraph.actualStationaryMetric_uniform_floor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
Five strict new reports, no repeated earlier source declarations counted.
