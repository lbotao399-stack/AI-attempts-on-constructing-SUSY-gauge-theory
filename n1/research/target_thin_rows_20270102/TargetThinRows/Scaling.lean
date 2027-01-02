import TargetThinRows.Vacuum

/-! One measured estimate per bare error suffices. Scaling does not require division by a lift norm or a nonzero row. -/

namespace TargetThinRows
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume TargetThinNull TargetThinRank Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A : ℕ → Type} [∀ s, NormedAddCommGroup (A s)] [∀ s, NormedSpace ℂ (A s)]
    {t : Chain E A} {r : t.Rates} {q : r.Schedule}
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
    {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
    {m n ν h : ℕ} {φ ψ : ℕ → ℕ} {T : Experiment X.R E}

theorem trace_smul (t : Chain E A) (z : ℂ) (x : A h) (s : ℕ) :
    t.trace h (z • x) s = z • t.trace h x s := by
  simpa using t.trace_sum (ν := 1) (fun _ => x) (fun _ => z) s

def Emission.corrected {k : ℕ+} (F : Emission (A h) k) : A h →ₗ[ℂ] Observable k where
  toFun := F.ren
  map_add' x y := by simp only [Emission.ren,map_add,add_smul]; abel
  map_smul' z x := by simp only [Emission.ren,map_smul,smul_sub,smul_eq_mul,mul_smul,RingHom.id_apply]

theorem lower_scale {C P d H : ℝ} {k : ℕ+} {β : ℝ}
    {F : Emission (A h) k} {W : Observable k} {x : A h}
    (hw : Lower q c β F W x C P d H) (z : ℂ) :
    Lower q c β F W (z • x) C P d H := by
  obtain ⟨M,hm⟩ := hw
  refine ⟨⟨fun s => ‖z‖ * M.value s,M.factor,M.distance,by rw [M.start,mul_zero],
    M.positive,M.unit,M.grows,M.budget,?_⟩, ?_⟩
  · intro s hs
    rw [trace_smul,norm_smul]
    refine (mul_le_mul_of_nonneg_left (M.descend s hs) (norm_nonneg z)).trans_eq ?_
    ring
  · change ‖latticeIntegral β c (F.corrected (z • x) * W)‖ ≤
      H * (‖t.trace h (z • x) 0‖ + ‖z‖ * M.value 0) * _
    rw [map_smul,smul_mul_assoc,scale_raw,norm_mul,trace_smul,norm_smul]
    refine (mul_le_mul_of_nonneg_left hm (norm_nonneg z)).trans_eq ?_
    ring

end
end TargetThinRows

#print axioms TargetThinRows.trace_smul
#print axioms TargetThinRows.Emission.corrected
#print axioms TargetThinRows.lower_scale
