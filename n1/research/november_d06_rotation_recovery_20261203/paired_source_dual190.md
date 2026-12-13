# R190 paired local conditional means give a genuine two-slot slow-source normal form

D06 Issue #300 / PR #303. Same base ea22f6011328b8a51c067bc824f6e6b863e54945, actual original Wilson–Majorana R134 law and R189 first band. Use the paired masks and same-law comparison of [adjacent_pair_heat190.md](adjacent_pair_heat190.md); also read R154 mask_gap154.md 199289fca28db4431575d9f1cfdf02c29449ab5c §2, R134 clip_entropy134.md 910b34a068585baa255d1135b4571d86ac7204f4 §§1–3 and R189 long_scalar_angular189.md 67aaa14817dc75b005183ca5421a4c4b59fab641. Original scalar mass reader q_x retains its complete finite polynomial trace and local gradient bounds; N divisible by 6 for the fixed-period translation orbit.

For each deterministic periodic pair layout S in the finite orbit, let B_x be a fine ball containing the complete read of q_x and take T_x=S∩B_x (possibly enlarged by the same fixed-size pair completion). Define
```
  j_x^S=q_x−P_(T_x)q_x,          r_x^S=P_(T_x)q_x−E q_x ,
  J_p^S=N^-2 Σ_x exp(i a p·x) j_x^S .
```
Here P_(T_x) holds the complement of T_x on the full original compact lattice; it does not freeze the free partner unless the chosen T_x excludes it. Nested conditioning gives P_S j_x^S=0 exactly. Both j_x^S and r_x^S are bounded and have complete read O(R), including q_x, T_x and the genuine interaction collar. Reason: every term of log weight not meeting T_x cancels in its normalized conditional, even if its projection still depends on other members of the global S via its collar. The old action is not truncated within that collar. At one held link the derivative of P_(T_x)q_x is the conditional mean of the derivative plus its covariance with the complete local log score; at free links the projected reader is independent of that coordinate. The scalar q_x, its derivatives and every such one-link log score have polynomial β bounds on all fields; the normalized conditional introduces no inverse rare-exterior weight. Derivatives vanish outside the complete read.

For each stored link, at most O(R⁴) centers contribute to its component of ∇_S J_p^S. Cauchy or the pointwise per-link sum with factor N^-2, then summing O(N⁴) stored links, gives ∥∇_S J_p^S∥²≤polyβ. Since P_S J_p^S=0, the strong gap gives ∥J_p^S∥²≤polyβ+C ε_pair N⁴≤polyβ; no uncontrolled mass covariance cap for the new local combination is assumed. Consequently, by (1) of the paired comparison, for bounded h,
```
  |〈J_p^S,h〉| ≤ polyβ (〈h,Ah〉 + ε_pair ||h||∞²)^(1/2).
```
This is an actual full-mode energy-dual bound for the explicitly removed part, not a two-independent-plaquette product calculation. Allowing T_x⊂S to include a shared-plaquette pair is new here. The remainder is a paired **conditional mean** on the fine held field, with no small cap beyond the argument just given.

Average the whole periodic/proper layouts with fixed equal weights to make R_p the Fourier transform of the genuine centered r_x^S averages; hence this source is translation-covariant and scalar under proper lattice symmetries. Put J_p=q_p−R_p. All preceding bounds hold for J_p by the triangle inequality. R_p has norm ≤polyβ at the selected mass by triangle using the original q_p cap (or squared cap after separate centering/averaging), and sup O(N²). Take h=H_t q_p or H_t R_p with actual long t of R189, and use positivity, stationarity and E_A(H_t h_0)≤C||h_0||²/(1+t). The two-slot covariance difference is exactly the sum of two pairings with J_p; in absolute value it is bounded by
```
   polyβ [t^-1/2 + N² sqrt(ε_pair)] .
```
After summing the first bounded radial band with a^-2 K^8, the two terms vanish respectively as a^7/10 polyβ and N^-153/160 polyβ (since 1/5−37/32=−153/160). This uses the bounded long heat, **not** an assertion about arbitrary unbounded hard slow-projector tests. The local replacement goes **inside** the actual long unmarked response with both distinct source slots and fixed normalization. It does not justify iterating the local projection indefinitely, matching it to the physical coarse field, a new bulk covariance decay, or a bound on the remaining retained conditional mean. No claim for tuned masses or the marked response.
