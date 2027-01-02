import TargetThinPolynomials.SiteGeometry

/-! Identify the product of the selected pieces, with the same order and no spectator, and bound its number of marked components. -/

namespace TargetThinPolynomials
noncomputable section
open Paper Matrix MeasureTheory TargetReconstruction TargetGenerationWords TargetThinVolume
open scoped Matrix.Norms.L2Operator ComplexOrder SchwartzMap
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
  {X : RawArray p K Z} {m n : ℕ} {c : SU2 → ℝ} {β : ℝ}

open TargetThinGluino
open TargetThinNull TargetThinAnnihilator
variable {l : List (Sample X m n)} {w : Word X.R} {δ : ℝ} {t r : ℕ}
def populationCap (t : ℕ) (w : Word X.R) :=
  w.length * (12 * (2*t + 1)^4)

def wordDegree (d : X.R → ℕ) (w : Word X.R) :=
  (w.map fun e => d e.1).sum

def wordCost (b : X.R → ℝ) (w : Word X.R) :=
  (w.map fun e => b e.1).prod

theorem sample_cap (hl : liveList (weight X m n) w l) (t : ℕ) :
    (marked (fun _ => t) place l).card ≤ populationCap t w := by
  have g := population (fun _ => t) place l (d := t) (fun _ _ => le_rfl)
  rwa [sample_len hl] at g

theorem pick_reduced (l : List (Sample X m n)) (t : ℕ) :
    reducedProduct (fun _ => t) place (fun a => X.Φ m n (label a) (place a)) l 1 1 =
      (l.map (pieceAt X m n t)).prod := by
  funext U
  rw [eval_list]
  simp only [reducedProduct, Pi.one_apply, one_mul, mul_one, processed]
  rfl

theorem pick_original (l : List (Sample X m n)) :
    originalProduct (fun a => X.Φ m n (label a) (place a)) l 1 1 =
      (l.map (atom X m n)).prod := by
  funext U
  rw [eval_list]
  simp only [originalProduct, Pi.one_apply, one_mul, mul_one]
  rfl

theorem pass_list {γ : Type*} (a : X.R → γ) (hl : liveList (weight X m n) w l) :
    (l.map fun i => a i.1.1) = w.map (fun e => a e.1) := by
  rw [← hl.1,List.map_map]
  rfl

end
end TargetThinPolynomials

#print axioms TargetThinPolynomials.populationCap
#print axioms TargetThinPolynomials.wordDegree
#print axioms TargetThinPolynomials.wordCost
#print axioms TargetThinPolynomials.sample_cap
#print axioms TargetThinPolynomials.pick_reduced
#print axioms TargetThinPolynomials.pick_original
#print axioms TargetThinPolynomials.pass_list
