import TargetBareDifferences.Equivariance
import TargetBareClover.Freedom

/-! One depth for the original centered reference, chosen before all period, cutoff and fit data. -/

namespace TargetBareDifferences
noncomputable section
open Matrix Paper TargetReconstruction
open TargetProductBridge Filter
open TargetBareClover (reference ColumnsMap descends allowed extend extend_on
  restriction equivariant commutes extend_real)

def ready (k : ℕ) := (prepare k).comp reference = (writePath []).comp reference

theorem depths : ∀ᶠ k in atTop, ready k := preset_linear reference

theorem original_columns {k : ℕ} (h : ready k) (r : ℝ) (F : End) (u : Field → ℂ) :
    fixed k r F (reference u) = F (reference u) := by
  have q : prepare k (reference u) = writePath [] (reference u) := DFunLike.congr_fun h u
  rw [fixed, LinearMap.comp_apply, q, keep]

theorem on_fit {k : ℕ} (h : ready k) (r : ℝ) {f : ColumnsMap} (d : descends f) :
    (fixed k r (extend f)).comp reference = f := by
  apply LinearMap.ext
  intro u
  rw [LinearMap.comp_apply, original_columns h, extend_on f d]

theorem restored_criterion {k : ℕ} (h : ready k) (r : ℝ) (f : ColumnsMap) :
    (∃ F : End, allowed F ∧ (fixed k r F).comp reference = f) ↔
    descends f ∧ Equivariant f := by
  constructor
  · rintro ⟨F,a,rfl⟩
    exact restriction (m := fixed k r F) (fun A B g => turns _ _ g (a A B g))
  · rintro ⟨d,e⟩
    exact ⟨extend f, commutes f d e, on_fit h r d⟩

theorem star_criterion {k : ℕ} (h : ready k) (r : ℝ) (f : ColumnsMap) :
    (∃ F : End, allowed F ∧ commutesStar F ∧ (fixed k r F).comp reference = f) ↔
    descends f ∧ Equivariant f ∧ ∀ u, BareReflected (f u) (f (labelAdjoint u)) := by
  constructor
  · rintro ⟨F,a,b,rfl⟩
    obtain ⟨d,e⟩ := restriction (m := fixed k r F) (fun A B g => turns _ _ g (a A B g))
    exact ⟨d,e,fun u => adjoints k r b _ _ (TargetBareClover.reflected u)⟩
  · rintro ⟨d,e,b⟩
    exact ⟨extend f,commutes f d e,fun _ _ => extend_real f d b,on_fit h r d⟩

def chooseMix (k : ℕ) (p : ℕ → ℝ) (N : ℕ → ℕ → ℕ+) (f : ℕ → ℕ → ColumnsMap) :=
  adapted k p N (fun m n => extend (f m n))

theorem row_laws {k : ℕ} (h : ready k) {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+}
    {f : ℕ → ℕ → ColumnsMap} {m n : ℕ} (d : descends (f m n)) (e : Equivariant (f m n)) :
    allowed (chooseMix k p N f m n) ∧
    (chooseMix k p N f m n).comp reference = f m n ∧
    ((∀ u, BareReflected (f m n u) (f m n (labelAdjoint u))) →
      commutesStar (chooseMix k p N f m n)) :=
  ⟨fun A B g => turns _ _ g (commutes _ d e A B g), on_fit h _ d,
    fun b => adjoints k _ (fun _ _ => extend_real _ d b)⟩

end
end TargetBareDifferences

#print axioms TargetBareDifferences.ready
#print axioms TargetBareDifferences.depths
#print axioms TargetBareDifferences.original_columns
#print axioms TargetBareDifferences.on_fit
#print axioms TargetBareDifferences.restored_criterion
#print axioms TargetBareDifferences.star_criterion
#print axioms TargetBareDifferences.chooseMix
#print axioms TargetBareDifferences.row_laws
