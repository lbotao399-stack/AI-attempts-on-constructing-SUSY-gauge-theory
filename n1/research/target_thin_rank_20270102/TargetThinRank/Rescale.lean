import TargetThinRank.Source

/-! Rescale the ordered exterior polynomial itself, including every repeated and vanishing term. -/

namespace TargetThinRank
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
open TargetThinNull
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : I → E →L[ℂ] ℂ} {H K : Submodule ℂ E}
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
  {m n : ℕ} {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W₀ : Word X.R → ℂ}

theorem pack_scale (X : RawArray p N Z) (m n : ℕ) (D : SumOf X.R) (t : ℂ) :
    pack X m n (TargetThinQuotient.scale t D) = t • pack X m n D := by
  induction D with
  | nil => simp [pack, TargetThinQuotient.scale]
  | cons a D ih =>
    change (t * a.1) • insertion X m n a.2 + pack X m n (TargetThinQuotient.scale t D) =
      t • (a.1 • insertion X m n a.2 + pack X m n D)
    rw [ih,smul_add,mul_smul]

theorem scale_row {R : Type} (T : Experiment R E) (x : E) (t : ℂ) :
    row T (t • x) = TargetThinQuotient.scale t (row T x) := by
  simp only [row,combination,TargetThinQuotient.scale,map_smul,Pi.smul_apply,smul_eq_mul,
    List.map_flatten,List.map_ofFn,Function.comp_def,List.map_map,mul_assoc]

theorem scaled_pack (T : Experiment X.R E) (x : E) (t : ℂ) :
    pack X m n (row T (t • x)) = t • pack X m n (row T x) := by
  rw [scale_row,pack_scale]

end
end TargetThinRank

#print axioms TargetThinRank.pack_scale
#print axioms TargetThinRank.scale_row
#print axioms TargetThinRank.scaled_pack
