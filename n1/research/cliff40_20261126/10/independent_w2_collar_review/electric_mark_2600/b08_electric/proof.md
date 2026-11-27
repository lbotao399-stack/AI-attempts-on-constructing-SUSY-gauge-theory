# Original N36 mixed far tail from source-marked h36, no Z35 or λ_ch

Pins original #53 9862aa2a Ward blob 6ba66af49… L67–132, stage25 original AP physical operator Eq.17,21–24, stage41 Eq.1–5,14–16, previous physical rail deletion. Same real m, β=8, spatial 36³, temporal AP/no screw, physical Gauss trace. The identity below is true on native marks, not on an assumed bounded electric relative operator.

At d=12, original magnetic sink uses X_M=T B T, with B the actual (bounded) rotated combination C(u1 I−u2 γ0) on native magnetic one-slice spinor; assign its spin vector components A_α. The opposite probe is the complete original electric source strip E_α with both temporal halves and original CAR order. We are bounding only magnetic–electric, not replacing the full χ probe. For physical ordered spectrum λ_r,λ_s,
 W_rs=λ_s^11 λ_r^21+λ_s^9 λ_r^23, q_rs=(λ_s²−λ_r²)/(λ_s²+λ_r²).
Use common Z=Tr_phys T^36 and Vs once for SUM/SUM. Pair normalization stays 1/(2 Vs Z). The exact desired mixed summand is W q λ_r λ_s Σ_α A_{α,rs} E_{α,sr}, no adjoint in the **target** spin contraction (contracted phases assigned in A). For actual q real, any real projection may take Re after the exact combination; do not convert to a square.

Define far mask J_b=max(λ_r,λ_s)≥b min(λ_r,λ_s) with b>1. Then
 |mixed_far| ≤ sqrt[M_A(b)·M_E(b)],
 M_A(b)=Σ_{J_b,α} W |q| λ_r²λ_s² |A_{α,rs}|²/(2 Vs Z),
 M_E(b)=Σ_{J_b,α} W |q| |E_{α,sr}|²/(2 Vs Z).
No need to form T^-1 or divide by individual λ in numerical code. This is two-sided normalized Hilbert Cauchy on original directed indices. Absorb all four positive powers into the FIRST squared overlap: W λ_r² λ_s² = λ_s^13 λ_r^23 + λ_s^11 λ_r^25, hence
 M_A(b) ≤ [Σα||Aα||²/(2 Vs)] [b^-13+b^-11+b^-23+b^-25].
The proof uses low/high ratio and row/column sums, giving actual Z^36 cancel, not shorter vacuum with guessed denominators. M_E(b)≤E_full, the ORIGINAL source-marked normalized h36:
  E_full=(Σα {Tr[T^11 Eα T^21 Eα†]+Tr[T^9 Eα T^23 Eα†]})/(2 Vs Z).
This is the reversed physical rail orientation (sum |E_{sr}|², not |E_{rs}|²), using actual complete electric strip adjoint on separated boundary, no replacement by magnetic Majorana frame. Each word has two genuine two-step marks and 32 unmarked steps, so SAME bare per-step normalization cancels and no λ_ch Z35/Z36 appears. This is a smaller direct supplier: one bounded nonnegative normalized original electric marked trace (or tighter far-only group). It is NOT an unmarked h36, nor a guarantee electric source norm relative to T². Do not approximate with local plaquette scalar or a signed forward mixed trace. Temporal ranges 11/21,9/23 literal.

Actionable acceptance cap. Stage25 one local magnetic spin row <=396 in bare normalization (prior source count), so projected SUM/SUM Aop≤16 (|u1|+|u2|)^2 396² Vs². Thus for u-budget |u1|+|u2|<=1 and ε_far=9.375e-9, b=64 needs E_full ≤ ε²/[8*396² Vs Q36] ≈1.10e-7; b=256 needs ≈.463; b=1024 needs ≈1.95e6. Exact rational caps in check.py. If actual normalized E_full or matched energetic far-only overlap available, choose threshold adaptively, move excluded points into signed middle block. In current pins no such actual value. If one can independently prove that the full reverse electric coherent tape equals one bounded explicit linear Grassmann polynomial on its reflected support, then its native squared-source trace has a route via GOOD inverse cutoff and Wick bad polynomial; this is separate required conjugate source identity, not assumed. Even if achieved, mixed-sign middle remains separate; P across masses and D still unknown.

Portable exact fixture: deliberately nonnormal electric strip, crossed-parity physical two-state spectrum, positive AP ordinary Z, original 13/23 and11/25 vs 11/21 and9/23 distinction. Reversal swap changes E_full, verify direct native arc algebra and that normalized Cauchy squared bound holds, and isotropic one-step scale cancels iff E carries squared scale. Fixture is NOT actual interacting spectrum. No GPU/samples/publish.
