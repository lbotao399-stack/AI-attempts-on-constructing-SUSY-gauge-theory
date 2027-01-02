import Mathlib.Tactic
namespace Step17Source.Occupied.Marked
noncomputable section
/-- Actual original scheduled sender prices (q/L^2,b); choose the original
block before the period, with true carry bounded by (C_0).
The statement pays the four scalar inequalities in the local raw reserve. -/
theorem actualOldNativeOriginalPreScalar432
    (L δ cd bf κ κmin q b C0 Cpath Ncap Ccarry W:ℝ)
    (hL:0<L)(hδ:0<δ)(hcd:0<cd)(hbf:0<bf)(hκ:0<κmin)(hκle:κmin≤κ)
    (hQ:0≤q)(hB:0≤b)(hC:0≤C0)(hP:0≤Cpath)(hN:0≤Ncap)
    (hCarry:0≤Ccarry)(hCc:Ccarry≤C0)
    (hL1:24*q*C0 ≤ L^2*(Real.sqrt cd*δ))
    (hL2:12*q*C0*Real.sqrt cd≤L^2*bf)
    (hL3:24*q*C0*Cpath*(Ncap+1)≤L^2*bf)
    (hW:24*b*C0≤Real.sqrt κmin*W)(hW0:0≤W):
    let Bfine:=q/L^2
    24*Bfine*Ccarry≤Real.sqrt cd*δ ∧
    12*Bfine*Ccarry*Real.sqrt cd≤bf ∧
    24*Bfine*Ccarry*Cpath*(Ncap+1)≤bf ∧
    24*b*Ccarry≤Real.sqrt κ*W:=by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · calc
      _≤24*(q/L^2)*C0:=by gcongr
      _=(24*q*C0)/L^2:=by ring
      _≤_ := (div_le_iff₀ (sq_pos_of_pos hL)).2 (by simpa [mul_comm] using hL1)
  · calc
      _≤12*(q/L^2)*C0*Real.sqrt cd:=by gcongr
      _=(12*q*C0*Real.sqrt cd)/L^2:=by ring
      _≤_ := (div_le_iff₀ (sq_pos_of_pos hL)).2 (by simpa [mul_comm] using hL2)
  · calc
      _≤24*(q/L^2)*C0*Cpath*(Ncap+1):=by gcongr
      _=(24*q*C0*Cpath*(Ncap+1))/L^2:=by ring
      _≤_ := (div_le_iff₀ (sq_pos_of_pos hL)).2 (by simpa [mul_comm] using hL3)
  · calc
      _≤24*b*C0:=by gcongr
      _≤Real.sqrt κmin*W:=hW
      _≤Real.sqrt κ*W:=mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hκle) hW0
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeOriginalPreScalar432
