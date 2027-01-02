import TargetThinNull.Order

/-! A finite list retains its coefficients and slot order. Use disjointness only for the words that occur in the two readings. -/

namespace TargetThinNull
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {m n : ℕ} {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W₀ : Word X.R → ℂ}

theorem finite_readout {A : Type} {ι : Type*} {l : Filter ι}
    {F : ι → Word A → ℂ} {W : Word A → ℂ} {D : SumOf A}
    (e : ∀ t ∈ D, Tendsto (fun i => F i t.2) l (𝓝 (W t.2))) :
    Tendsto (fun i => applySum (F i) D) l (𝓝 (applySum W D)) := by
  induction D with
  | nil => simpa [applySum] using (tendsto_const_nhds (x := (0:ℂ)) (f := l))
  | cons t D ih =>
    exact ((e t (List.mem_cons_self ..)).const_mul t.1).add
      (ih (fun s hs => e s (List.mem_cons_of_mem _ hs)))

theorem with_spectator (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W₀)
    (grow : Tendsto (fun i => p (ψ i)) atTop atTop)
    {D : SumOf X.R} {q : Word X.R} (a : ∀ t ∈ D, Disjoined (t.2 ++ q)) :
    Tendsto (fun k => applySum (readout X c β φ ψ k) (extend D q))
      stages (𝓝 (applySum W₀ (extend D q))) := by
  apply finite_readout
  intro t ht
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
  exact selected hS hW grow (a s hs)

theorem standalone (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W₀)
    (grow : Tendsto (fun i => p (ψ i)) atTop atTop)
    {D : SumOf X.R} {q : Word X.R} (a : ∀ t ∈ D, Disjoined (t.2 ++ q)) :
    Tendsto (fun k => applySum (readout X c β φ ψ k) D)
      stages (𝓝 (applySum W₀ D)) := by
  apply finite_readout
  intro t ht
  exact selected hS hW grow
    ⟨fun e he => (a t ht).1 _ (List.mem_append_left _ he),
      (List.pairwise_append.mp (a t ht).2).1⟩

end
end TargetThinNull

#print axioms TargetThinNull.finite_readout
#print axioms TargetThinNull.with_spectator
#print axioms TargetThinNull.standalone
