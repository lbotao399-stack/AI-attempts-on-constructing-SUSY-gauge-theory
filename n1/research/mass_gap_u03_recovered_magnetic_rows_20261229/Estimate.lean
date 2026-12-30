import Recovered.Family

/-! Both Schur bounds hold with a single copy of the actual coefficient mass. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualFiniteSU2OverlapU01 (Config Op Slot)
variable {n k : ℕ} [NeZero n] {a b r : ℝ} {s : Selection} {A : Config n}
open XuGap.ActualStationaryGeneratedRoster948
open XuGap.ActualStationaryCompleteRadius948
open XuGap.ActualStationaryCompleteFamilyBudget948
open XuGap.ActualStationaryCountableMarkedEval948
variable {X Y M L : Type*} [Fintype X] [Fintype Y]

def edges (G : Matrix X X ℂ) (t : ℝ) : Prop :=
  (∀ i, ∑ j, ‖G i j‖ ≤ t) ∧ (∀ j, ∑ i, ‖G i j‖ ≤ t)

theorem widen {G : Matrix X X ℂ} (h : edges G a) (u : a ≤ b) : edges G b :=
  ⟨fun i => (h.1 i).trans u,fun j => (h.2 j).trans u⟩

theorem edges_add {G H : Matrix X X ℂ} (g : edges G a) (h : edges H b) :
    edges (G+H) (a+b) := by
  constructor
  · intro i
    refine le_trans ?_ (add_le_add (g.1 i) (h.1 i))
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun j _ => norm_add_le _ _)
  · intro j
    refine le_trans ?_ (add_le_add (g.2 j) (h.2 j))
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => norm_add_le _ _)

theorem edges_map {G : Matrix X X ℂ} {H : Matrix Y Y ℂ} (g : edges G a)
    (e : Y ≃ X) (h : ∀ i j, ‖H i j‖ = ‖G (e i) (e j)‖) :
    edges H a := by
  constructor
  · intro i
    simp_rw [h]
    exact (e.sum_comp (fun j => ‖G (e i) j‖)).trans_le (g.1 _)
  · intro j
    simp_rw [h]
    exact (e.sum_comp (fun i => ‖G i (e j)‖)).trans_le (g.2 _)

theorem family_edges (q : A ∈ patch (reference s.ε n) ((n:ℝ)⁻¹^4))
    {F : Family X M L k} {d : X → X → ℝ} {ρ : X → M → ℝ} {z : M → LoopSlot n}
    (hd : ∀ x y, 0 ≤ d x y) (hp : ∀ x m, 0 ≤ ρ x m) (ha : 0 ≤ a)
    (hw : charged F d ρ z) (h : window n k a)
    (g : budget F d ρ a b) :
    F.absRead (sample A z) ∧
    edges (F.read (sample A z)) (b * (markPrice s * (n:ℝ)⁻¹^2)) := by
  obtain ⟨u,v⟩ := family_sum q hd hp ha hw h g.1
  have hp' := mark_pos s
  have t : 0 ≤ markPrice s * (n:ℝ)⁻¹^2 := by positivity
  refine ⟨u,?_,?_⟩
  · intro i
    refine (Finset.sum_le_sum (fun j _ => v i j)).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (g.2.1 i) t
  · intro j
    refine (Finset.sum_le_sum (fun i _ => v i j)).trans ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (g.2.2 j) t

#print axioms XuGap.MagneticGrid.Recovered.edges
#print axioms XuGap.MagneticGrid.Recovered.widen
#print axioms XuGap.MagneticGrid.Recovered.edges_add
#print axioms XuGap.MagneticGrid.Recovered.edges_map
#print axioms XuGap.MagneticGrid.Recovered.family_edges

end XuGap.MagneticGrid.Recovered
end
