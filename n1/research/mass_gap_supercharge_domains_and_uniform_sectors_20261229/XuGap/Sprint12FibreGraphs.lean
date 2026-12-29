import XuGap.Sprint12DirectIntegral

/-!
# Exact fibre graphs using only actions on finite-energy cuts

All equalities of sections are tested separately at each vector and cut.
No common exceptional set over the uncountable Hilbert space is used.
-/
noncomputable section
open MeasureTheory
namespace XuGap.Sprint12
variable {Λ : Type*} [MeasurableSpace Λ] {μ : Measure Λ}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {E : Λ → Type*} [∀ a, NormedAddCommGroup (E a)] [∀ a, InnerProductSpace ℂ (E a)]
  [∀ a, CompleteSpace (E a)] {D : Submodule ℂ H} {P : ℝ → H →L[ℂ] H}
  {d : (a : Λ) → Submodule ℂ (E a)} {p : (a : Λ) → ℝ → E a →L[ℂ] E a}
  (J : Sections μ H E) (S : Superalgebra D) (r : EnergyCut (S.P 0) P)
  (s : (a : Λ) → Superalgebra (d a)) (c : ∀ a, EnergyCut ((s a).P 0) (p a))

/-- Intertwining only the bounded projection and the bounded action after it. -/
structure CutRead (A : Module.End ℂ D) (B : (a : Λ) → Module.End ℂ (d a)) : Prop where
  project : ∀ (n : ℕ) (x : H), ∀ᵐ a ∂μ, J.read (P n x) a = p a n (J.read x a)
  action : ∀ (n : ℕ) (x : H), ∀ᵐ a ∂μ,
    J.read (A (cut r n x)) a = (B a (cut (c a) n (J.read x a)) : E a)

theorem fibreGraph {A A' : Module.End ℂ D} {B B' : (a : Λ) → Module.End ℂ (d a)}
    (hA : Pair r A A') (hB : ∀ a, Pair (c a) (B a) (B' a))
    (f : CutRead J S r s c A B) (x y : H) :
    (x,y) ∈ (op A).closure.graph ↔
      ∀ᵐ a ∂μ, (J.read x a,J.read y a) ∈ (op (B a)).closure.graph := by
  rw [hA.graph_iff]
  constructor
  · intro h
    have eq : ∀ᵐ a ∂μ, ∀ n : ℕ, p a n (J.read y a) =
        (B a (cut (c a) n (J.read x a)) : E a) := by
      apply ae_all_iff.mpr
      intro n
      filter_upwards [f.project n y, f.action n x] with a proj act
      rw [← proj, h n, act]
    filter_upwards [eq] with a ha
    exact ((hB a).graph_iff _ _).mpr ha
  · intro h n
    apply J.faithful
    filter_upwards [h, f.project n y, f.action n x] with a ha proj act
    rw [proj, act]
    exact (hB a).graphCut ha n

/-- A pair of chiral graph equalities including the Hilbert adjoints. -/
theorem fibreChiral (i : Fin 2)
    (q : CutRead J S r s c (S.Q i) (fun a => (s a).Q i))
    (b : CutRead J S r s c (S.bar i) (fun a => (s a).bar i)) (x y : H) :
    ((x,y) ∈ (op (S.Q i)).closure.graph ↔
      ∀ᵐ a ∂μ, (J.read x a,J.read y a) ∈ (op ((s a).Q i)).closure.graph) ∧
    ((x,y) ∈ (op (S.Q i)).closure.adjoint.graph ↔
      ∀ᵐ a ∂μ, (J.read x a,J.read y a) ∈ (op ((s a).Q i)).closure.adjoint.graph) := by
  simp_rw [(chiralAdjoints S r i).1, fun a => (chiralAdjoints (s a) (c a) i).1]
  exact ⟨fibreGraph J S r s c (chiralPair S r i)
    (fun a => chiralPair (s a) (c a) i) q x y,
    fibreGraph J S r s c (chiralPair S r i).flip
    (fun a => (chiralPair (s a) (c a) i).flip) b x y⟩

variable (f : ∀ k, CutRead J S r s c (realQ S k) (fun a => realQ (s a) k))
include f

theorem fibreColumn (x : H) (y : Index → H) :
    (x,y) ∈ closure (coreColumn S) ↔
      ∀ᵐ a ∂μ, column (s a) (J.read x a) (fun k => J.read (y k) a) := by
  rw [jointClosure S r]
  unfold column
  rw [ae_all_iff]
  exact forall_congr' fun k => fibreGraph J S r s c (realPair S r k)
    (fun a => realPair (s a) (c a) k) (f k) x (y k)

/-- Existence of four *global* output sections supplies the necessary
square integrability. Mere a.e. membership in the fibre domains would not. -/
theorem fibreDomain (x : H) :
    Form S r x ↔ ∃ y : Index → H,
      ∀ᵐ a ∂μ, column (s a) (J.read x a) (fun k => J.read (y k) a) := by
  rw [← columnDomain S r]
  exact exists_congr fun y => (jointClosure S r x y).symm.trans (fibreColumn J S r s c f x y)

theorem fibreCost {x : H} {y : Index → H} (h : (x,y) ∈ closure (coreColumn S)) :
    ∀ᵐ a ∂μ, Form (s a) (c a) (J.read x a) ∧
      (∑ k, ‖J.read (y k) a‖^2) = 8 * energy (s a) (c a) (J.read x a) := by
  filter_upwards [(fibreColumn J S r s c f x y).mp h] with a ha
  exact ⟨(columnDomain (s a) (c a) _).mp ⟨_,ha⟩,jointCost (s a) (c a) ha⟩

end XuGap.Sprint12

#print axioms XuGap.Sprint12.fibreGraph
#print axioms XuGap.Sprint12.fibreChiral
#print axioms XuGap.Sprint12.fibreColumn
#print axioms XuGap.Sprint12.fibreDomain
#print axioms XuGap.Sprint12.fibreCost
