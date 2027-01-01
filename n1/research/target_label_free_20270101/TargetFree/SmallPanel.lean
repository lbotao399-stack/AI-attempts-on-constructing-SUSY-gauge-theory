import TargetFree.SpinPairs

/-! A fixed panel needs at most thirty two-point readings and one single.
The chosen determinant has just 26 rows. -/

namespace TargetFree
open TargetLabelMotion
open Matrix Complex TargetReconstruction Paper
open scoped ComplexConjugate
noncomputable section

open Filter
open scoped Topology

abbrev Rows := Option Labels

def centerRows (w : Labels → ℂ) : (Rows → ℂ) →ₗ[ℂ] (Labels → ℂ) where
  toFun t i := t (some i) - w i * t none
  map_add' a b := by ext; simp; ring
  map_smul' z a := by ext; simp; ring

theorem from_31 (v : Rows → Index → ℂ) (w : Labels → ℂ)
    (hc : LinearIndependent ℂ (fun l i => v (some i) l - w i * v none l)) :
    ∃ q : Index → Rows, Function.Injective q ∧ (Matrix.of (v ∘ q)).det ≠ 0 := by
  have h : LinearIndependent ℂ (fun l r => v r l) := LinearIndependent.of_comp (centerRows w) hc
  have h' : Function.Injective (Matrix.of v).mulVec := Matrix.mulVec_injective_iff.mpr h
  exact TargetLabelMotion.select v fun _ _ he => h' (funext he)

variable {f g : Test}
def menu (s : Separated f g) (u : Labels → Bare) : Rows → Slot Bare
  | none => loneSlot Bare s
  | some i => lastSlot s (u i)

theorem menu_form (s : Separated f g) (u : Labels → Bare) (r : Rows) (v : Bare) :
    (menu s u r).fill v =
      match r with
      | none => [(v,g)]
      | some i => [(u i,f),(v,g)] := by cases r <;> rfl

variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X : RawArray p N Z} {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ}
variable {φ ψ : ℕ → ℕ} {S : ℕ → Word X.R → ℂ} {W : Word X.R → ℂ}
variable {mix : ℕ → ℕ → Bare →ₗ[ℂ] Bare} {ι : Bare →ₗ[ℂ] X.R}
  {ref : (Field → ℂ) →ₗ[ℂ] Bare}

theorem select_pairs (h : IsBare X mix ι) (hc : IsCutoff c)
    (hp : Tendsto (fun i => p (ψ i)) atTop atTop)
    (hS : X.CutoffLimit c β φ S) (hW : PeriodLimit ψ S W)
    (mono : StrictMono φ) (hn : NullReference X ι c β ref)
    (s : Separated f g) (u : Labels → Bare)
    (hl : LinearIndependent ℂ (fun l : Index => fun i =>
      connected W f g (ι (u i)) (X.b (unit l)))) :
    ∃ q : Index → Rows, Function.Injective q ∧
      test p N c β mix ref φ ψ (menu s u ∘ q) := by
  let v (r : Rows) (l : Index) := W (((menu s u r).map ι).fill (X.b (unit l)))
  obtain ⟨q,hq,hd⟩ := from_31 v (fun i => W [(ι (u i),f)]) hl
  exact ⟨q,hq,(test_iff h hc hp hS hW mono hn _).mpr hd⟩

end
end TargetFree

#print axioms TargetFree.Rows
#print axioms TargetFree.centerRows
#print axioms TargetFree.from_31
#print axioms TargetFree.menu
#print axioms TargetFree.menu_form
#print axioms TargetFree.select_pairs
