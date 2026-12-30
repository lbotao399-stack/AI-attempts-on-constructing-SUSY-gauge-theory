import ThermalWords.PacketControl

/-! Entrywise response control implies the one-sided test and supplies the physical bounds needed for the moving reflection plane. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {B C : ℝ}
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords
variable {u m β : ℝ} {U : Config n}
variable {L : Config n → ℝ} {f g : Config n → ℂ} {β' t : ℝ}
open LatticeDag.BoundsSplit LatticeDag.OneMap
variable {tr : Trajectory} {i N k : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
open scoped ComplexOrder
variable {d : ℕ} {r : ℝ}

theorem LoopBound.direction (h : LoopBound D i μ W) : DirectionTest D i μ W := by
  obtain ⟨B,_,b⟩ := h
  intro c r hr _
  obtain ⟨s,hs,h1,he⟩ := small_scale hr (price_nonneg c)
  have hp : 0 ≤ price c * s := mul_nonneg (price_nonneg c) hs.le
  filter_upwards [b s hs h1] with N hN
  obtain ⟨β',u,d,a,q,t,_,w⟩ := hN
  refine ⟨β',u,d,a,q,t.mono hs (by linarith),0,le_rfl,?_⟩
  have hf := form_cost (M:=responseGrid D i N μ W β' u d) (T:=fun _ _ => 0)
    (r:=s) c (fun x y => by simpa using w x y)
  have hz : quadratic c (fun _ _ => 0) = 0 := by simp [quadratic]
  rw [hz,sub_zero] at hf
  rw [Complex.ofReal_zero,add_zero]
  exact hf.trans (by linarith)

theorem LoopBound.bounded (h : LoopBound D i μ W) (p : NumberData D z) (hd : 0 < δ)
    (hw : ∀ j, Strict tr i μ δ D.G (W j)) :
    ∃ C : ℝ, ∀ᶠ N in atTop, ∀ x y, ‖shiftMatrix D i N μ W x y‖ ≤ C := by
  obtain ⟨B,_,b⟩ := h
  refine ⟨B+(B+3),?_⟩
  filter_upwards [b 1 one_pos le_rfl,boxes tr i,mean_positive p hd hw] with N hN hn hp x y
  obtain ⟨β',u,d,hb,hu,t,g,w⟩ := hN
  have hy := sharp_diagonal ((gram_iff _).mpr (hp β' hb u hu)) g x y
  have he := local_error hn (packet_good D i N μ (W x) (W y))
    one_pos le_rfl (denominatorA_nz tr i N) (t.2 x y) hy (w x y)
  rw [one_mul] at he
  change ‖rawMatrix D i N μ W x y / denominatorA tr i N‖ ≤ _
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (denominatorA_nz tr i N)),original_entry]
  refine (norm_le_norm_add_norm_sub (denominatorA tr i N * meanGrid D i N μ W β' u x y) _).trans ?_
  rw [norm_sub_rev,norm_mul,add_mul,mul_comm B]
  exact add_le_add (mul_le_mul_of_nonneg_left hy (norm_nonneg _)) he

#print axioms ThermalWords.LoopBound.direction
#print axioms ThermalWords.LoopBound.bounded

end ThermalWords
end
