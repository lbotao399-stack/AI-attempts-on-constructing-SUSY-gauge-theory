import StripBound.Read

/-! Only the first segment is carried through the seam. -/
noncomputable section
namespace StripBound
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag LatticeDag.BoundsSplit
open scoped ComplexConjugate
variable {tr : Trajectory} {D : Notes tr} {i : ℕ}
variable {A : Finset Label} {d δ a b c t ℓ : ℝ} {μ ν : Fin 4} {u v w : Word}
variable {α : Type*} {f : α → Word} {x y z : List α} {H : ℕ}
variable {J : α → α} {θ : Fin 4 → Label → Label}
variable {h : ℝ} {L : Word → ℝ} {m : ℕ}
variable {r : ℕ} {B C X : ℝ} {S : List (Fin 4)}
open LatticeDag.FieldNodes
variable {𝒰 : Ultrafilter ℕ}
def AtSeam (D : Notes tr) (i : ℕ) : Prop :=
  ∀ (𝓥 : Finset Label) (S : Finset (Fin 4 → ℤ)) (par : Label → ZMod 2) (δ : ℝ) (q : Fin 4 → ℤ),
    (∀ V ∈ 𝓥, V ∈ D.G ∧ IsPar D V (par V)) → 0 < δ → ∀ᶠ N in atTop, ∀ w : List (Mark × (Fin 4 → ℤ)),
      (∀ s ∈ w, s.1.1 ∈ 𝓥 ∧ s.2 ∈ S) → Inside tr i δ (w.map Prod.fst) →
      Inside tr i δ (w.map (wrap D i q)) →
        wordVal D.R D.z i N (w.map (wrap D i q)) =
          (w.map fun s => seamSign (par s.1.1) s.2).prod * wordVal D.R D.z i N (w.map Prod.fst)

def direction (μ : Fin 4) (k : ℤ) : Fin 4 → ℤ := fun ν => if ν = μ then k else 0

theorem wrap_along (D : Notes tr) (i : ℕ) (μ : Fin 4) (k : ℤ) (p : Mark) :
    wrap D i (direction μ k) (p,0) = shiftM (axis μ (D.a₀ * k)) p := by
  have e : wrapVec D i (direction μ k) 0 = axis μ (D.a₀ * k) := by
    ext ν
    change D.a₀ * (direction μ k ν : ℝ) + tr.side i * (((0 : Fin 4 → ℤ) ν) : ℝ) = _
    simp only [component,direction]
    split <;> simp
  exact congrArg (fun v => shiftM v p) e

theorem wrap_once (D : Notes tr) (i : ℕ) (μ : Fin 4) (k : ℤ) (p : Mark) :
    wrap D i (direction μ k) (p,direction μ 1) =
      shiftM (axis μ (D.a₀ * k + tr.side i)) p := by
  have e : wrapVec D i (direction μ k) (direction μ 1) =
      axis μ (D.a₀ * k + tr.side i) := by
    ext ν
    change D.a₀ * (direction μ k ν : ℝ) + tr.side i * (direction μ 1 ν : ℝ) = _
    simp only [component,direction]
    split <;> simp
  exact congrArg (fun v => shiftM v p) e

theorem unit_signs (par : Label → ZMod 2) (w : List (Mark × (Fin 4 → ℤ))) :
    ‖(w.map fun s => seamSign (par s.1.1) s.2).prod‖ = 1 := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [List.map_cons,List.prod_cons,norm_mul,ih,mul_one]
    unfold seamSign
    split <;> simp

def colored (μ : Fin 4) (u v : Word) :=
  v.map (fun p => (p, (0 : Fin 4 → ℤ))) ++ u.map (fun p => (p,direction μ 1))

theorem before (μ : Fin 4) (u v : Word) :
    (colored μ u v).map Prod.fst = v ++ u := by simp [colored,Function.comp_def]

theorem after (D : Notes tr) (i : ℕ) (μ : Fin 4) (k : ℤ) (u v : Word) :
    (colored μ u v).map (wrap D i (direction μ k)) =
      slide μ (D.a₀ * k) v ++ slide μ (D.a₀ * k + tr.side i) u := by
  simp only [colored,slide,List.map_append,List.map_map,Function.comp_def,wrap_along,wrap_once]

#print axioms StripBound.AtSeam
#print axioms StripBound.direction
#print axioms StripBound.wrap_along
#print axioms StripBound.wrap_once
#print axioms StripBound.unit_signs
#print axioms StripBound.colored
#print axioms StripBound.before
#print axioms StripBound.after

end StripBound
end
