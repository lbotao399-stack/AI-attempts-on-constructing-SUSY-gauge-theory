import OrderedLinks.Evaluate

/-! Any nonzero ordered derivative forces topological support, including on the boundary. This requires no assumed differentiability of the cutoff. -/
namespace XuGap.OrderedLinks
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open Filter Topology
open scoped ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m n : ℕ} {t : ℝ} {V : Config m}
    {h : Fin n → Link m → Fin 3 → ℝ}

theorem support {g : Config m → ℝ} (a : successive t g h V ≠ 0) :
    (0 : Fin n → ℝ) ∈ tsupport (g ∘ ordered (slots h) V t) := by
  by_contra e
  have q := notMem_tsupport_iff_eventuallyEq.mp e
  have d := (evaluate (N := n) le_rfl (f := fun _ => 0) contDiff_const q.symm).2
  have z := (WickJets.constant n (0 : Fin n → ℝ) (0:ℝ)).2 n le_rfl
  rw [norm_zero,mul_zero] at z
  exact a (norm_le_zero_iff.mp (d.trans z))

open TreeSlice (sector Supported)
variable {l : ℕ} [NeZero l] [NeZero m] {A₀ : Config (l*m)}
    {fine : Finset (PatchGap.Plaquette (l*m))} {bonds : Finset (Link m)}
    {D W : ℝ} {Q : Config m}

theorem sector_support (χ : FrozenLog.Profile) (hd : 0 < D) (hw : 0 < W) (ht : 0 < t)
    (nz : successive t (fun Z => sector χ D W t A₀ Z Q fine bonds) h V ≠ 0) :
    Supported D W t A₀ V Q fine bonds := by
  have q := TreeSlice.support χ (B := fun _ => A₀) (Y := ordered (slots h) V t)
    (Z := fun _ => Q) hd hw ht (fun _ => continuous_const)
    (fun b => FrozenLog.chord_cont.comp ((continuous_ordered b).mul continuous_const.inv))
    (support nz)
  rw [center] at q
  exact q

end
end XuGap.OrderedLinks
#print axioms XuGap.OrderedLinks.support
#print axioms XuGap.OrderedLinks.sector_support
