import NativeWindow.Programme

/-! Every bounded word is unchanged for all cutoffs once its filtration is reached. The onset can precede the full family of tests. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open GoT LatticeGap
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.OneMap
open WeightTurn (window window_fixes window_dim)
open NativeDelay (truncate Rising window_small window_cap window_refl window_parity)
namespace NativeWindow

variable {tr : Trajectory} {i N n d k : ℕ} {m : ℕ → ℕ} {v : Label}
variable {R R' : Renormalization tr} {D : Notes tr}
variable {A : Finset Label} {w : BoundsSplit.Word} {δ ε M : ℝ}
variable {P : Programme} {X : LatticeGap.Xi.Auxiliary P}
  {o : Ordered.Fields P} {B : Notes P.tr}

theorem fixed (h : ∀ p ∈ w, p.1 ∈ Label.dim d) (e : d ≤ n) : cut n w = w := by
  unfold cut
  calc
    w.map (mark n) = w.map id := by
      apply List.map_congr_left
      intro p t
      exact Prod.ext (window_fixes (dim_mono e (h p t))) rfl
    _ = w := List.map_id w

theorem eventually_fixed (p : Tendsto m atTop atTop) (A : Finset Label) :
    ∀ᶠ i in atTop, ∀ w : BoundsSplit.Word, (∀ q ∈ w, q.1 ∈ A) → cut (m i) w = w := by
  filter_upwards [p.eventually (eventually_ge_atTop (height A))] with i e
  exact fun _ f => fixed (fun x a => low A _ (f x a)) e

theorem list_fixed (p : Tendsto m atTop atTop) (w : BoundsSplit.Word) :
    ∀ᶠ i in atTop, cut (m i) w = w := by
  classical
  filter_upwards [eventually_fixed p (w.map Prod.fst).toFinset] with i a
  exact a w fun _ y => List.mem_toFinset.mpr (List.mem_map_of_mem y)

theorem many (p : Tendsto m atTop atTop) (h : ManyFieldsO D) : ManyFieldsO (notes D m) := by
  intro S g
  obtain ⟨C,K,r,a⟩ := h S g
  refine ⟨C,K,r,?_⟩
  filter_upwards [a,eventually_fixed p S] with i t e
  intro ε w g u s v b
  filter_upwards [t ε w g u s v b] with N q
  change ‖wordO (truncate D.R m) (scalar m D.z) i N w‖ ≤ _
  rw [cut_ordered,e w s]
  exact q

theorem compare (p : Tendsto m atTop atTop) {z : NativeDelay.Scalar}
    (h : MassComparisonO R z D) :
    MassComparisonO (truncate R m) (scalar m z) (notes D m) := by
  intro S k ρ ε s u
  obtain ⟨r,a⟩ := h S k ρ ε s u
  refine ⟨r,?_⟩
  filter_upwards [a,eventually_fixed p S] with i t e
  intro η b
  filter_upwards [t η b] with N q
  intro w l
  change ‖wordO (truncate R m) (scalar m z) i N w -
    wordO (truncate D.R m) (scalar m D.z) i N w‖ ≤ η
  rw [cut_ordered,cut_ordered,e w l.label]
  exact q w l

theorem filled (p : Tendsto m atTop atTop) (h : FilledCellsO D) : FilledCellsO (notes D m) := by
  intro S k l δ s t u
  obtain ⟨K,r,g,f⟩ := h S k l δ s t u
  refine ⟨K,r,g,?_⟩
  filter_upwards [f,eventually_fixed p S] with i a e
  intro H b
  filter_upwards [a H b] with N q
  intro w l
  have j : ∀ z ∈ w, z.1 ∈ S := by
    intro z hz
    obtain ⟨_,_,r',_⟩ := l.mem hz
    exact r'
  change ‖wordO (truncate D.R m) (scalar m D.z) i N w‖ ≤ _
  rw [cut_ordered,e w j]
  exact q w l

end NativeWindow

#print axioms NativeWindow.fixed
#print axioms NativeWindow.eventually_fixed
#print axioms NativeWindow.list_fixed
#print axioms NativeWindow.many
#print axioms NativeWindow.compare
#print axioms NativeWindow.filled
