import SectorGap.JetChoice

/-!
# Exact finite observables preserved by the choice of representatives

The comparison is before taking either limit and before any
hypothesis on correlation bounds. All labels of weight at most
eleven are covered simultaneously, at every period and spacing.
-/

noncomputable section
open GoT LatticeGap LatticeGap.Xi LatticeDag
namespace SectorGap.LocalOrder.Jets
variable {tr : Trajectory} (R : Renormalization tr) (i N : ℕ)

theorem low_coefficient {k : ℕ} {V : Label} (h : V ∈ Label.dim k) (γ : List (Fin 4))
    (d : k ≤ 11 + 2*γ.length) :
    (adjust R).ren i N V γ = R.ren i N V γ :=
  best_low (by omega : k - 2*γ.length ≤ 11) (R.ren_dim i N k V h γ).1

def Low (V : Label) := ∃ k ≤ 11, V ∈ Label.dim k

theorem low_ren {V : Label} (h : Low V) : (adjust R).ren i N V = R.ren i N V := by
  obtain ⟨k,d,h⟩ := h
  exact Finsupp.ext fun γ => low_coefficient R i N h γ (by omega)

theorem low_smear {V : Label} (h : Low V) (f : Test) :
    (adjust R).smear i N V f = R.smear i N V f := by
  funext U
  rw [Renormalization.smear,low_ren R i N h]
  rfl

theorem low_field {V : Label} (h : Low V) (f : Test) :
    (adjust R).field i N V f = R.field i N V f := by
  funext U
  rw [Renormalization.field,low_smear R i N h]
  rfl

theorem low_A (w : Word Label) (h : ∀ p ∈ w, Low p.1) :
    LatticeGap.Xi.corrA (adjust R) i N w = LatticeGap.Xi.corrA R i N w := by
  unfold LatticeGap.Xi.corrA
  apply congrArg
  funext U
  congr 1
  exact List.map_congr_left fun p hp => congrFun (low_field R i N (h p hp) p.2) U

theorem below_winding {l : List Factor} {n : ℕ} (d : wordWeight l < 6 + 2*n)
    (h : Wick.Grouped l) : Wick.Allowed n l := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons p l ih =>
    change p.1.weight + wordWeight l < 6 + 2*n at d
    obtain ⟨a,b⟩ := List.pairwise_cons.mp h
    refine List.pairwise_cons.mpr ⟨?_,ih (by omega) b⟩
    intro q hq
    have u := Wick.letter_bound hq
    have s := a q hq
    rcases p with ⟨(_|⟨ds,i⟩),_⟩ <;> rcases q with ⟨(_|⟨es,j⟩),_⟩ <;> try exact trivial
    simp only [Letter.weight] at u d
    exact ⟨s,by omega⟩

theorem low_allowed {k n : ℕ} (b : k ≤ 11) (large : 3 ≤ n) :
    rawDim k ≤ Wick.allowedSpace n := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨l,_,e,rfl⟩
  exact Submodule.subset_span ⟨l,below_winding (by omega) (grouped_small (e.trans b)),rfl⟩

theorem low_order (w : Word Label) (h : ∀ p ∈ w, Low p.1)
    (large : 3 ≤ tr.size i N) :
    LatticeGap.Xi.corrA R i N w = Ordered.corrAO (Wick.transform (adjust R)) i N w := by
  rw [← low_A R i N w h]
  refine Wick.correlations _ _ _ _ fun p hp γ => ?_
  obtain ⟨k,d,v⟩ := h p hp
  exact low_allowed (by omega : k - 2*γ.length ≤ 11) large ((adjust R).ren_dim i N k p.1 v γ).1

end SectorGap.LocalOrder.Jets

#print axioms SectorGap.LocalOrder.Jets.low_coefficient
#print axioms SectorGap.LocalOrder.Jets.low_ren
#print axioms SectorGap.LocalOrder.Jets.low_smear
#print axioms SectorGap.LocalOrder.Jets.low_field
#print axioms SectorGap.LocalOrder.Jets.low_A
#print axioms SectorGap.LocalOrder.Jets.below_winding
#print axioms SectorGap.LocalOrder.Jets.low_order
