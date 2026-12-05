# Marked AP sign bootstrap at true normalization, including Gaussian cofactor amplification

Work with the original ordinary AP Wilson–Majorana vacuum P(U), original Wilson weight w_β(U), and β_N=4 log N. A raw fixed-format finite insertion is
  
  Q(U)=∫ [dλ] O(U,λ) exp(−λ^T C D_W λ/2)
  
with the **same** oriented AP Berezin measure as P, no loss of ordered contacts. For fixed finitely many Grassmann slots and link words of bounded per-link occurrence, Q is complex or real polynomial of uniformly bounded degree in each one link's quaternion; full spacetime scope and number of summands can grow polynomially with N. This covers the complete raw literal S_0, T_0, χ pairings and the earlier CW(8)–(10),(19)–(21) shifted linear defect, cubic quartic with probe, and fixed-order contacts in their full raw combination. Fixed-order mass/coupling variations can be included when expressed as all corresponding local vertex sums and raw vacuum/Wilson contacts, not as a ratio of incomplete pieces. Canonically inserted B^{-1} or inverse Dirac factors are justified here only when they are **the same complete continued Grassmann polynomial** or separately bounded. An isolated individual Wick term Pf×(A^-1)_{ij}(A^-1)_{kl} can have a pole at Pf zero; the complete quartic Pf minor, with its plus/minus/plus terms, is polynomial. No isolated inverse-selected insertion is silently assumed to have fixed degree.

## 1. Neither a Pf cofactor nor a complex polarization loses the local small-ball exponent

Expand Q by the explicit finite ordered Grassmann monomials:
  
  Q(U)=Σ_I q_I(U) ε_I Pf(A(U)_{I^c}),   A=C D_W.
  
Degree in one pivot link remains uniformly bounded because A depends on that link only in the finite spin-color rows at its endpoints. Marked gauge coefficients add only their bounded per-link degree; large linear combinations, real/complex probe phases, and contact subtraction can cancel terms but cannot raise this degree. The local norm argument of vacuum_pfaffian_sign.md applies to |p(q)| for complex polynomials using exactly the same finite-dimensional L1 estimate; it does not require fixed sign. Consequently in the normalized auxiliary law with density |Q| w_β, uniformly conditional on all other links,
  
  Prob_Q(codim-two angular tube of radius r) ≤ C_{D_Q} (1+β) r².
  
If Q≡0 the resulting estimates are tautological; null fine conditionals are ignored under that law. There is no power loss in β or r from the cofactor. The degree changes only constants, requiring the prefactor of the allowable logarithmic mass window possibly to shrink.

The 4D deterministic cutoff/IMS argument likewise does not use the vacuum as local density. Fix D_* large enough to bound both original P and all actual complete Q's under discussion. Choose universal κ_0>0 small for the corresponding conditional constant. Define
  
  B={λ_min(M_4^AP) ≤ 2κ_0/(1+β_N)}.
  
The same genuine compact localization and disjoint-pivot product upper then yield simultaneously for X=P,Q
  ∫_B |X| w_β ≤ ε_N ∫ |X| w_β,  ε_N≤exp[−c(1+β_N)²].
The key comparison is of the **whole low-Wilson-Rayleigh event**, not merely Pf<0: it is deterministic, so the same B can be bounded under several different normalized raw polynomial laws without pretending the laws coincide. It works for a fixed number of independent full AP histories too by using the original product Wilson weight, bounding each pivot in the joint |Q| conditional, and union bounding their B events. Keep all degrees bounded per individual link.

## 2. Bootstrap absolute marked amplitude in true AP partition units

Assume original |m|≤κ_0/[2(1+β_N)], not that the unknown desired tuning satisfies this. On B^c the actual Euclidean Wilson operator is uniformly accretive:
  
  Re⟨ψ,D_W ψ⟩ ≥ [m+κ_0/(1+β_N)]||ψ||² ≥ κ_0/[2(1+β_N)] ||ψ||².
  
Thus ||A^-1||≤C(1+β_N) (C includes the fixed charge conjugation convention), including the full numerical AP seam. For any term with 2r fermion insertions, the exact normalized Gaussian moment on B^c is a Pfaffian with at most (2r−1)!! pairings. Each pairing has magnitude ≤||A^-1||. Let L_Q(N,β) denote a proven upper bound on the sum of the absolute original gauge coefficients of these finite summands, including any explicit spatial averaging, fixed couplings and finite contact terms; usual literal local sums and fixed-order derivatives have polynomial L_Q. Then on B^c
  
  |Q| ≤ |P| M_Q,  M_Q = L_Q (2r_max−1)!! [C(1+β_N)]^{r_max},
  
taking max over fixed r if needed. It follows, with no pointwise estimate on B or assumption that Q/P stays bounded there, that
  
  (1−ε_N)∫ |Q| w_β ≤ ∫_{B^c}|Q| w_β ≤ M_Q Z_abs.
  
The first inequality uses Q's own tilted event estimate, not the vacuum probability; it is precisely what avoids missing amplified marked rare fields. Combined with the vacuum sign result and Pf<0⊂B, this proves
  
  (1/Z_AP) ∫ |Q| w_β ≤ C M_Q,
  (1/Z_AP) ∫_{P<0}|Q| w_β ≤ C ε_N M_Q.
  
These are comparisons in the original physical *partition* normalization. Multiplying by original 1/N_s³ or extra fixed known source prefactors simply multiplies both sides. At β_N=4 log N any fixed polynomial M_Q leaves superpolynomial smallness exp[−Ω((log N)²)] in the second bound. A source with coefficient growth e^{o(β_N²)} is also covered if its per-link degrees and insertion count remain bounded; one cannot instead bound an arbitrary history-dependent ratio with growing degree.

For example let A_raw=(1/Z_AP)∫ Q w_β, and A_ref=(1/Z_abs)∫ sgn(P) Q w_β, the reweighted original correlator with the vacuum Pf sign removed. By the triangle inequality and both vacuum and marked tails, |A_raw−A_ref|≤C ε_N M_Q. There is no inference of positivity or sign for Q itself. The same estimate controls finite determinants/products absolutely after explicit polynomial bounds on each normalized input, and for a joint raw polynomial two-history determinant the above same normalization extends directly. It does not give a bound relative to a tiny signed Ward projection, propagated physical odd current or determinant: these may have scale e^{-cN}, much smaller than e^{-c log²N}. It gives no mass bracket or score gate.

## 3. What this says about contacts and arithmetic

The prior exact complete CW fixture established raw cubic as −2 times the derivative of the marked numerator; it is that polynomial, not the derivative of the normalized ratio without the vacuum term, to which the estimate applies. Current marks in legal positive-time orientation still require the actual AP ordering and both arcs; the per-link degree theorem does not alter the source. Products of finitely many marked factors at the same history are covered only if they arise as a genuine bounded-insertion polynomial (or direct product of bounded-degree raw polynomials with the corresponding known vacuum normalization). In particular a formula involving Q_1 Q_2/P on one history is unsupported unless its actual Grassmann completion removes the pole. This distinction is essential to the claimed no-loss conditional power.

Exact independent check_X3_native_marked_full_complementary_minor.mjs passed 273,880 integer/mod-65537 checks for the complete Pf-complementary minor versus the raw inverse on an explicitly singular-limit family. At the zero the P-times-individual-Wick-pairing driving coefficient is nonzero, producing a simple pole, while the full three quartic pairings exactly cancel it. This validates the necessity of retaining the full polynomial, in addition to the earlier complete original cubic/shifted source fixtures; it is not a transport or ambient numerical simulation.