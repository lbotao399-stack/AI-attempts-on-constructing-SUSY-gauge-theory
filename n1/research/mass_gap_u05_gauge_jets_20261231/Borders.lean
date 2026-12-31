import TensorJets.Data

/-! # Derivative columns before taking either limit -/

noncomputable section
namespace TensorJets
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000

open Filter Topology Function LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.Symmetry
open scoped ContDiff
variable {n : ℕ} {P Q : Raw} {μ ν : Fin 4}
open GoT hiding eps
open LatticeDag LatticeDag.Xi LatticeDag.Ordered DerivativeFields TotalJets
open Module Matrix
variable {E I : Type} [AddCommGroup E] [Module ℂ E]
variable {r : ℕ} {P₀ : Programme} {Y : Ordered.Fields P₀}
variable {U : I → E → ℕ → ℕ → ℂ} {B : I → ℕ → ℕ → ℂ}

/-! Expansion of a fixed column without any continuity assumption on the other columns. -/

/-- Replace just the first column of a bordered determinant. -/
def firstColumn (q : I → Dual ℂ E) (p : I) (u : Fin r → I) (w : Fin r → E) :
    Dual ℂ E where
  toFun x := ((minor q p u (DerivativeFields.join 0 w)).updateCol (.inl 0)
    (LinearMap.pi (q ∘ DerivativeFields.join p u) x)).det
  map_add' _ _ := by rw [map_add,det_updateCol_add]
  map_smul' _ _ := by rw [map_smul,det_updateCol_smul]; rfl

theorem firstColumn_eq (q : I → Dual ℂ E) (p : I) (u : Fin r → I) (w : Fin r → E)
    (x : E) : firstColumn q p u w x =
      (minor q p u (DerivativeFields.join x w)).det := by
  unfold firstColumn
  change ((minor _ _ _ _).updateCol _ _).det = _
  congr 1
  ext i j
  cases j with
  | inl a =>
    rw [Subsingleton.elim a (0:Fin 1),Matrix.updateCol_self]
    rfl
  | inr a =>
    rw [Matrix.updateCol_ne Sum.inr_ne_inl]
    rfl

theorem tiny_on_span {ι : Type} (e : Basis ι ℂ E) (L : ℕ → ℕ → Dual ℂ E)
    (h : ∀ j, Tiny fun i N => L i N (e j)) (x : E) :
    Tiny fun i N => L i N x := by
  have hx : x ∈ Submodule.span ℂ (Set.range e) := by rw [e.span_eq]; trivial
  induction hx using Submodule.span_induction with
  | mem _ a => obtain ⟨j,rfl⟩ := a; exact h j
  | zero => simp only [map_zero]; exact Split.Tiny.zero
  | add _ _ _ _ a b => simp only [map_add]; exact a.add b
  | smul c _ _ a => simp only [map_smul,smul_eq_mul]; exact Split.Tiny.smul a c

theorem panels_column [FiniteDimensional ℂ E] (L : ℕ → ℕ → I → Dual ℂ E)
    (x : E) (g : ∀ p z i N, U p z i N = L i N p z)
    (d : ∀ p i N, B p i N = L i N p x) : Panels U B := by
  intro r _ p u _ h a
  let e := finBasis ℂ E
  let A := fun i N => firstColumn (L i N) p u (e ∘ a)
  have b (z : E) (i N : ℕ) :
      A i N z = (cell U p u (DerivativeFields.join z (e ∘ a)) i N).det := by
    rw [show A i N z = _ from firstColumn_eq _ _ _ _ z]
    congr 1
    ext l k
    exact (g _ _ _ _).symm
  have t := tiny_on_span e A (by
    intro j
    refine (h (DerivativeFields.join j a)).congr fun i N => ?_
    rw [b]
    congr 1
    ext l k
    cases k <;> rfl) x
  refine t.congr fun i N => ?_
  have m := border_eq_minor (q := L i N) (b := fun p => B p i N) (x := x)
    (fun p => (d p i N).symm) p u (e ∘ a)
  unfold A
  rw [firstColumn_eq,← m]
  congr 1
  ext l k
  cases l <;> cases k <;> simp [border,extra,g,e]

/-! All derivative minor tests follow from unaugmented ones at finite cutoff. -/

theorem panel_border [FiniteDimensional ℂ E] (h : Panels U B)
    (hr : r ≤ finrank ℂ E) (g : Drop U (r+1)) : BorderTest U B r := by
  intro p u hu
  refine h r hr p u hu ?_
  intro a
  let e : Fin (r+1) ≃ Side r := (Fintype.equivFinOfCardEq
    (show Fintype.card (Side r) = r+1 by simp [Side,add_comm])).symm
  refine (g (DerivativeFields.join p u ∘ e) (hu.comp e.injective) (a ∘ e)).congr fun i N => ?_
  exact Matrix.det_submatrix_equiv_self e (cell U p u (finBasis ℂ E ∘ a) i N)

def cutoffRow (R : Renormalization P₀.tr) (s : Selection P₀.R) (n : ℕ)
    (i N : ℕ) (p : Probe) : Dual ℂ (Label.dim (n+2)) where
  toFun V := read R s p V i N
  map_add' V W := corrAO_add R _ _ p.V p.f p.j V W
  map_smul' c V := corrAO_smul R _ _ p.V p.f p.j c V

theorem cutoff_column {R : Renormalization P₀.tr} (h : Compatible R)
    (s : Selection P₀.R) (μ : Fin 4) (n : ℕ) (V : Label) (v : V ∈ Label.dim n) :
    Panels (columns R s n) (want R s μ V) := by
  refine panels_column (cutoffRow R s n) ⟨D μ V,D_level μ _ _ v⟩
    (fun _ _ _ _ => rfl) (fun p i N => ?_)
  exact (h.ordered_words μ _ _ p.V p.f p.j V).symm

theorem no_borders (h : Compatible Y.R) : TestMinors P₀ Y :=
  fun s μ n a => cutoff_column h s μ n _ (finBasis ℂ (Label.dim n) a).property

theorem no_extra (h : Compatible Y.R) (g : UpperTests P₀ Y) : ExtraTests P₀ Y := by
  intro s μ n a
  refine panel_border (no_borders h s μ n a) ?_ (g s (n+2))
  exact Nat.sub_le _ _

#print axioms TensorJets.firstColumn
#print axioms TensorJets.firstColumn_eq
#print axioms TensorJets.tiny_on_span
#print axioms TensorJets.panels_column
#print axioms TensorJets.panel_border
#print axioms TensorJets.cutoffRow
#print axioms TensorJets.cutoff_column
#print axioms TensorJets.no_borders
#print axioms TensorJets.no_extra

end TensorJets
end
