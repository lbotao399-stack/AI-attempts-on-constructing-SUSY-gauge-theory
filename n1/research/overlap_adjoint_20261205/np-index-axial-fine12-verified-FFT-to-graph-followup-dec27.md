# Fine12 full interval FFT and end-to-end graph follow-up
27 Dec UTC, signed 945_scope_review. Research only. Companion np-index-axial-verified-FFT-error-budget-dec27.md. The updated direct scalar Nyquist comparison script is retained here as cert_q_scalar_clifford_generic_fine12_nyquist_dec27.py; the earlier p1000-specific version remains pinned unchanged.

## Fine12 complete FFT certificate and end-to-end graph receipt
Fine12 all 20736 external literal q′ interval FFT completed exit0, runtime155.14s after trig setup, maximum entry width3.882731722942845e−11. Every full earlier ordinary FFT value covered, all 81 tighter direct scalar interval q entries at p1000 nested including exact diagonal zeros. Full q bounds SHA 9e380d30048ba50bad824b1da2c1b147fdbc6ca27b120306fbc0a56b05b01172 cert_q_scalar_fft_fine12_bounds_dec27.npz; log d19c47c702f68e6647d2c170ce5820ce1a391f0b21f30f4d807bc720973fb9f9 cert_q_scalar_fft_fine12_dec27.log.
End-to-end interval FFT output extracted to actual fine aliases (midpoint Nyquist wrap sign corrected by polarization phases), then actual covariance and interval Schur graph without direct q input. Fine12 p=πe0/2 p1000 all81 literal aliases interval-negative, full trace [-0.5898430528253821,-0.5898430441206809], per input color [-7.111340818207249e−6,-7.111340713260525e−6]. Contains independent direct scalar q interval graph and previous dense floating reference. This establishes entire finite pipeline computationally with rigorous arithmetic.
SHA:
200624526070ee98597c6a6bdd649624a6917902a48267bec04f62168cd241bc cert_q_fft_to_alias_fine12_dec27.py
263dc422a107bffd0193ef0dcd6cb4a368f9a87bc5ebd07a80d1348fe00b70ab cert_q_fft_fine12_p1000_bounds_dec27.npz
a2734b0295e20589ccd5829097f7ace937c72cbe6d16a5b47b6b8167d0587ed2 cert_graph_fft_p_fine12_orbits_dec27.py
57a44862884db9b2f79f57e1b5a422c35061af46923fc12a6ede6071ed3a0aa9 cert_graph_fft_fine12_p1000_bounds_dec27.npz
b34ae92617fc320b129cd66b420ff81be35cafd0d7e2d2b4461cb23d60d428af cert_graph_fft_fine12_p1000_dec27.log

### Additional fine12 Nyquist exact sign block
If any nonprofile fine momentum component k_j=π modulo2π, reflection j preserves periodic wave; in midpoint coordinates ordinary vector reflection −1 in link j and wrap phase −1 cancel, so effective ordinary link transform is identity, but pseudoscalar derivative picks det=-1 (profile axis unchanged). Thus q′=0 identically. Also q′=0 if all nonprofile fine components zero by reflections. At Nyquist coarse m_j=2 on Nc4, signed reflection maps alias l_j→−l_j−1 modulo3, not simply −l_j. Coarse stabilizer signed permutation exact under these wrap phases. For p2000 (p=πe0) direct scalar interval q and generic actual covariance graph give 54 nonzero alias instances (all strictly negative) and 27 exact zeros. Full trace [-0.11611653079790402,-0.11611653079789108], per input color [-1.3999388840410882e−6,-1.3999388840409322e−6]. Formal ±p mixed pair duplicates correctly handled as p0 selfinverse normalization, prior proof. SHA:
a620483a310b10d3a06b7e1a44145e830e493b152ddf47186a7efa8b533279b9 cert_graph_generic_p_fine12_orbits_dec27.py
4046808999cb2261688745953b9b9d921b5639ad2b4e281c726e9c829a18d363 cert_q_scalar_clifford_generic_fine12_dec27.py (updated phase-correct comparison of signed Nyquist midpoint values; direct formula unchanged)
ac824d1f79a941ac4c041cd7617845871ad5be891947cec676f701f6276bfed9 cert_q_scalar_clifford_fine12_p2000_bounds_dec27.npz
0f10e491eb06c4d8fb10f68e39e523894f8928ae09410857be9580f5f4dd863d cert_graph_generic_fine12_p2000_bounds_dec27.npz
f527b14eee91b7d837096eedb4e31a4dee719fdd9f0e302a045805d3140644d2 cert_graph_generic_fine12_p2000_dec27.log
All local scratch, finite ideal only. No continuum/native inference.