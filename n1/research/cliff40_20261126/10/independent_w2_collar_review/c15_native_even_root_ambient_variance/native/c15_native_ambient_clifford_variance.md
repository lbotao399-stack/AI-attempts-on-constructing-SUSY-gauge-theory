# C15 ambient Clifford moment reduction and native between-field variance obstruction

Original selected AP N6→2 positive lifted law: m=−1/2592,b=1,βW=8, all intercell compact SU2, actual .003 identity-centered intra-cell rooted chart. Target remains the original full four marked T/I output cap law z=log2 with 60 true output Haar marginals; reference z=0 is the same full W·Pf law with original root frames uniform. Pins October 3456e5e75cf8d4cd558955a5c7638fba2d68f464 (Block b5b53828c5fb3fe94e1a69a4b0a24625371290ad, Patch 1ba0ee683120d9355e9501b8139a31e8b8b752b8), NOTE15 17afe8b9a789252b287ff4faab11af546ad16052/e1a695158d0d8dc34b9537e7fa439afc77c68f79. This is an exact broad structural reduction and a native strict between-field obstruction, not a measurement of whole selected moment values.

For the genuine carried S=I−Q L^-1 Q*, form the 12×12 same-origin spin/color block, and expand S=Σ_I Γ_I⊗B_I in the ordered original four gamma words. Quaternion-Majorana reality B conjugate(S) B^-1=S with B=γ1γ3 makes the Clifford color coefficients real since all Γ_I have the same reality and are an independent complex matrix basis. γ5-Hermiticity makes the scalar E=B_empty and pseudoscalar F=B_0123 real symmetric (compare coefficients in S†=γ5 S γ5). For spin1 and spin2, only these two words have nonzero real diagonals. Original γ5 diagonal is (−1,−1,+1,+1). Therefore the real color diagonal blocks in the earlier full-root supplier are exactly H=E−F and K=E+F, with no orientation approximation.

Let T=tr E, U=tr F, a=||E−TI/3||_F² and b=||F−UI/3||_F². At each full native fine field, original independent Haar perpendicular color pair (e_j,e_k) gives X=e_j^T H e_j,Y=e_k^T K e_k, M=(X+Y)/2,N=(X−Y)/2. Then
   E_root M=T/3, E_root N=−U/3,
   Var_root M=a/30+b/10, Var_root N=a/10+b/30.
In fact Var_root X=2||H°||²/15, Var_root Y=2||K°||²/15 and Cov_root(X,Y)=−tr(H°K°)/15, directly by exact S² and conditional perpendicular second moments. Hence ambient
   V0=Var_0 M= Var_{fine}(T)/9+ E_fine[a/30+b/10],
   Q0=E_0 N²= E_fine[U²/9+a/10+b/30].
The original x3 reflection gives E_fine U=0, but not U²=0. For the canonical quartet with odd A02,A03, both original odd means vanish by the exact actual reflection/color symmetry. Consequently
   G4(0)=P0 + Var_fine(T)/9 − E_fine U²/9 − E_fine a/15 + E_fine b/15,
where P0 is the full original same-field sum of the two squared odd components under the same W·Pf. This split isolates the true nonnegative between-field scalar trace variance, versus the negative scalar color-anisotropy contribution, before any outer normalization. These components can be generated from six original coarse RHS without separate ensembles, and all root angles are algebraic. A weighted mix of already-evaluated conditional quartets necessarily misses the first variance unless it restores the exact between-field term.

## Strict actual obstruction, directed on the original operator

Compare complete physical flat AP links I with actual fundamental temporal holonomy T=i on the native entire fine t=1 seam and all other links I. They both fall inside the original selected support and have the SAME Wilson action, zero, but different original adjoint shift (positive diagonal +1,−1,−1 across this seam) and same exact native Q; no phase convention change, e.g. AP t=5 seam signs remain in both moves. Independent exact integer residual certification at Q*S projected inverse gives trace T intervals
  flat    [2.0033272284276,2.0033273553850],
  twisted [2.0193185688521,2.0193186958095].
Trace drift >.0159 and conditional E_root M drift >.0053. Sparse Chebyshev only proposes vectors; verifier rounds to denominator 2^39 then applies the exact rational original Wilson spin hopping and factored signed Q*Q with integer residual. D=2592·2^39 denominator; per RHS exact norm <1e−8 and lift gap .4726 supplies true inverse error. Trace of projected coarse contraction is then enclosed using exact rational native signed Q and same error, not declared by float solve. Both are gauge-inequivalent torus holonomies; not two synthetic probability laws. The trace changes continuously on full supported fine field, so two disjoint genuine open neighborhoods with positive W·Pf mass p_f,p_t retain E_root M gap >.0052. The exact between-field variance term therefore exceeds p_f p_t (.0052)^2: it cannot simply be zeroed, even in a gauge-invariant joint classification with flat field strength. No useful calibrated lower bound on these p values or on global sign follows. Obtaining that sign requires direct estimates of the full displayed W·Pf moment groups.

## Important observation-price correction

The <1.013 four-cap comparison from the temporal seam packets integrates coarse root orientations and therefore applies to the denominator and **root-orientation-invariant** observables/coupling events (including the seam prevalence upper). Temporal sign invariance ALONE is not enough for an original inserted observable depending on the actual orientation. Use the established separate conditional even-root likelihood comparison T_even<1.016 for the quartet P,V,Q (c15_native_even_noise_fourth_order.md, with specific parity and variance via infimum). The safe sufficient measured negative gate is Q0>1.032(P0+V0), not the 1.013-squared factor tentatively suggested with the seam prevalence record. No changes to pure seam denominator, continuous coupling stratum prevalence or full angular upper there.

Replay OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 python -I -B -W error exact_scalar_trace.py using conda NumPy/SciPy and pinned native_six_rhs.py in same dir. No Git/sampling/GPU.

