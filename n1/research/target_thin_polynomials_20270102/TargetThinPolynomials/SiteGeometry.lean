import TargetThinGluino.Clearance
import TargetThinPolynomials.Insertion
import TargetThinPolynomials.Sites

/-! A live assignment of lattice sites and parities inherits uniform periodic clearance from the support condition on the original test word. -/

namespace TargetThinPolynomials
noncomputable section
open Paper Matrix MeasureTheory TargetReconstruction TargetGenerationWords TargetThinVolume
open scoped Matrix.Norms.L2Operator ComplexOrder SchwartzMap
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
  {X : RawArray p K Z} {m n : ℕ} {c : SU2 → ℝ} {β : ℝ}

open TargetThinGluino
open TargetThinNull TargetThinAnnihilator
variable {l : List (Sample X m n)} {w : Word X.R} {δ : ℝ} {t r : ℕ}
def place (i : Sample X m n) := i.2.1

def label (i : Sample X m n) := arm X i.1.1 i.2.2

theorem support_meets (hl : liveList (weight X m n) w l) {a : Sample X m n}
    (ha : a ∈ l) :
    wrapped (p m) a.2.2 a.1.2 (position (p m / K m n) (place a)) ≠ 0 :=
  right_ne_zero_of_mul (hl.2 a ha)

theorem sample_clear (hl : liveList (weight X m n) w l)
    (hd : 0 < p m) (hs : Apart (p m) δ w)
    (hk : 2 * (p m / K m n) * ((t + t + r : ℕ) : ℝ) ≤ δ) :
    l.Pairwise (TargetThinAnnihilator.clearance (fun _ => t) place r) := by
  have h : l.Pairwise (fun a b => splitSupport (p m) δ a.1.2 b.1.2) := by
    have he : (l.map Prod.fst).Pairwise (fun a b => splitSupport (p m) δ a.2 b.2) := by
      rw [hl.1]
      exact hs.2
    rw [List.pairwise_map] at he
    exact he
  refine h.imp_of_mem ?_
  intro a b ha hb hab
  have hm := (TargetThinGluino.clearance hd hab (support_meets hl ha) (support_meets hl hb))
  have ha' : 0 < 2 * (p m / K m n) := by positivity
  have he := (mul_le_mul_iff_right₀ ha').mp (hk.trans hm)
  exact_mod_cast he

theorem sample_sub {a : Sample X m n} (hl : liveList (weight X m n) w l)
    (ha : a ∈ l) : a.1 ∈ w := by
  rw [← hl.1]
  exact List.mem_map.mpr ⟨a,ha,rfl⟩

theorem sample_len (hl : liveList (weight X m n) w l) : l.length = w.length :=
  by simpa only [List.length_map] using congrArg List.length hl.1

end
end TargetThinPolynomials

#print axioms TargetThinPolynomials.place
#print axioms TargetThinPolynomials.label
#print axioms TargetThinPolynomials.support_meets
#print axioms TargetThinPolynomials.sample_clear
#print axioms TargetThinPolynomials.sample_sub
#print axioms TargetThinPolynomials.sample_len
