import Su2Spatial.Products

/-! First contract the original approximation error with the full operator. Only the chosen local polynomial needs a degree bound. This also permits repeated dressing. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 700000
set_option maxRecDepth 4000

open Torus
variable {b d k : ℕ} {c a : BoxScalar} {P Q : BoxTest}
variable {r : ℕ → FixedRegulator} {m : ℝ}

variable {J : Type} {L : Filter J} {s : J → FixedRegulator}

theorem uniformLimit.dress (h : uniformLimit L s m P) (hs : controlledCells L s m)
    (hm : 0 < m) (hu : m ≤ 1) :
    uniformLimit L s m (fun r => dressSource r overlap (P r)) := by
  refine ⟨fun r => (dress_contraction (h.finite r)).1,?_⟩
  intro ε hε
  obtain ⟨b,X,hX,hx⟩ := h.near (ε/2) (half_pos hε)
  obtain ⟨M,_,hb⟩ := hs hX
  obtain ⟨d,hd⟩ := hX.spatial.degree
  obtain ⟨p,hp⟩ := dress_polynomial_uniform d M hm hu (ε/2) (half_pos hε)
  refine ⟨b+(1+2*p),_,hX.polynomial p,?_⟩
  filter_upwards [hx,hb] with j hj hj'
  have f := h.finite (s j)
  have x := hX.spatial.finite (s j) m
  have he := (dress_contraction (f.sub x)).2.trans_lt hj
  have ha : dressSource (s j) overlap (P (s j)-X (s j)) =
      dressSource (s j) overlap (P (s j)) - dressSource (s j) overlap (X (s j)) := by
    funext U
    simp only [dressSource,Pi.sub_apply,map_sub]
  rw [ha] at he
  obtain ⟨u,v,hv,_⟩ := hp p le_rfl (s j) m le_rfl _ x (hd d le_rfl (s j)) hj'
  have ht := test_triangle ((dress_contraction f).1.sub u) (u.sub v)
  conv_lhs at ht => rw [sub_add_sub_cancel]
  exact ht.trans_lt ((add_lt_add he hv).trans_eq (add_halves ε))

theorem uniformLimit.times {F : Fin k → BoxTest} (h : ∀ i, uniformLimit L s m (F i))
    (hs : controlledCells L s m) (t : Fin k → ℤ) :
    uniformLimit L s m (fun r => timeWord r (fun i => F i r) t) := by
  induction k with
  | zero =>
    simp only [timeWord,List.ofFn_zero,List.prod_nil]
    exact (cellTest.unit (b:=0)).close
  | succ k ih =>
    have g := ih (F:=fun i => F i.succ) (fun i => h i.succ) (fun i => t i.succ)
    simp only [timeWord,List.ofFn_succ,List.prod_cons]
    exact ((h 0).time (t 0)).mul g hs

end Thermal.Su2Construction
end
