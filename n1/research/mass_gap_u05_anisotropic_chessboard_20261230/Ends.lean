import StripBound.Period
import StripBound.Temporal

/-! An ordered endpoint fits one strip with a strict, state-dependent margin. -/
noncomputable section
namespace StripBound
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag LatticeDag.BoundsSplit
open scoped ComplexConjugate
open LatticeDag.FieldNodes
variable {o : Ops} {G : Points} {S : Schwinger}
variable {u v w z : Word} {p q : Mark} {f g : Test} {U V W : Label}
variable {a b t s δ ℓ ε : ℝ} {x y : E4} {j k m n : ℕ}
variable {θ : Fin 4 → Label → Label}
variable {F K : Packet}
variable {l l' : Word} {N M r : ℕ} {A : Finset Label} {h B X R κ : ℝ}
variable {tr : Trajectory} {D : Notes tr} {P : Budget D A}
variable {χ : Renormalization tr} {z₀ : MassLift.Scalar} {σ : Selection χ}
structure EndAt (t ℓ : ℝ) (w : Word) : Prop where
  ord : Ordered w
  lo : After t w
  hi : Before (t+ℓ) w

def window (w : Word) := ⋃ j : Fin w.length, tsupport (testsOf w j)

theorem window_mem (hp : p ∈ w) (hx : x ∈ tsupport p.2) : x ∈ window w := by
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hp
  exact Set.mem_iUnion.mpr ⟨j,hx⟩

theorem window_compact (h : Ordered w) : IsCompact (window w) :=
  isCompact_iUnion fun j => ((in_order h).1 j).isCompact

theorem EndAt.margin (g : EndAt t ℓ w) :
    ∃ κ, 0 < κ ∧ Band 0 (t+κ) (t+ℓ-κ) w := by
  let f (x : E4) := min (x 0-t) (t+ℓ-x 0)
  have a : ∀ x ∈ window w, 0 < f x := by
    intro x hx
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
    exact lt_min (sub_pos.mpr (g.lo _ (List.get_mem w j) x hj))
      (sub_pos.mpr (g.hi _ (List.get_mem w j) x hj))
  have b : Continuous f := by unfold f; fun_prop
  obtain ⟨κ,c,d⟩ := (window_compact g.ord).exists_forall_le' b.continuousOn a
  refine ⟨κ,c,fun p hp x hx => ?_⟩
  have h := le_min_iff.mp (d x (window_mem hp hx))
  constructor <;> linarith

theorem EndAt.room (g : EndAt t ℓ w) (grid : Grid D)
    (labels : ∀ p ∈ w, p.1 ∈ A) (r : ℕ) :
    ∃ s B κ, Admissible D s ∧ 1 ≤ B ∧ 0 < κ ∧ κ ≤ 1 ∧
      Room A D.a₀ s κ r B t ℓ w := by
  obtain ⟨ρ,d,hd,z,y⟩ := MassLift.margin (disjoint_tests g.ord)
  obtain ⟨a,ha,b⟩ := g.margin
  let κ := min 1 (min a d)
  have hκ : 0 < κ := lt_min zero_lt_one (lt_min ha hd)
  have k : κ ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  have k' : κ ≤ d := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨s,c,e⟩ := large_width grid (2*(ρ+1+D.a₀))
  obtain ⟨B,hB⟩ := (w.finite_toSet.image (fun p => MassLift.gauge r p.2)).exists_le
  have time : Band 0 (-(s/2)+1+D.a₀) (s/2-1-D.a₀) w := by
    intro p hp x hx
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hp
    have p₀ : ‖x‖ ≤ ρ := by simpa using Metric.mem_closedBall.mp (z j hx)
    have h := (PiLp.norm_apply_le x 0).trans p₀
    rw [Real.norm_eq_abs,abs_le] at h
    constructor <;> linarith
  refine ⟨s,max 1 B,κ,e,le_max_left _ _,hκ,min_le_left _ _,labels,?_,
    b.widen (by linarith) (by linarith),?_,?_,?_⟩
  · exact List.pairwise_iff_get.mpr fun i j hij _ hx _ hy => k'.trans (y i j hij _ hx _ hy)
  · intro ν _ p hp x hx
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hp
    have p₀ : ‖x‖ ≤ ρ := by simpa using Metric.mem_closedBall.mp (z j hx)
    have h := (PiLp.norm_apply_le x ν).trans p₀
    rw [Real.norm_eq_abs,abs_le] at h
    constructor <;> linarith [grid.pos]
  · intro p hp
    exact ⟨0,by simpa only [zero_sub,zero_add] using time.subword (List.singleton_sublist.mpr hp)⟩
  exact fun p hp j hj => (MassLift.gauge_le hj _).trans
    ((hB _ (Set.mem_image_of_mem _ hp)).trans (le_max_right _ _))

#print axioms StripBound.EndAt
#print axioms StripBound.window
#print axioms StripBound.window_mem
#print axioms StripBound.window_compact
#print axioms StripBound.EndAt.margin
#print axioms StripBound.EndAt.room

end StripBound
end
