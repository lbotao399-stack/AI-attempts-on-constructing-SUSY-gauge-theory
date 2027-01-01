import MassBridge.Coordinate

/-! Extend the adjacent-swap proof of LatticeDag.BoundsSplit.Conventions.perm to individually ordered products and the original positive sea. -/
noncomputable section
namespace MassBridge
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory GoT LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact
open LatticeDag.Exchange PairedWords BoundaryWords LatticeMove
variable {tr : Trajectory} {i N k l : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
variable {V : Label} {w : Word}

theorem ordered_par (hC : Conventions D) (hV : V ∈ D.G) :
    ∃ p, ∀ i N f U, fieldAt D i N (V,f) U ∈ Par (tr.size i N) p := by
  obtain ⟨p,h⟩ := hC.par hV
  refine ⟨p,fun i N f U => ?_⟩
  have e := order_parity (h i N f U)
  simpa only [centered,map_sub,order_constant] using e

theorem mass_perm {D : Notes tr} (hC : Conventions D) (i N : ℕ) {w w' : Word} (hw : ∀ p ∈ w, p.1 ∈ D.G)
    (hp : w.Perm w') : ‖massWord D i N w‖ = ‖massWord D i N w'‖ := by
  have key : ∃ s : ℂ, ‖s‖ = 1 ∧ ∀ U, BoundaryWords.inserted D i N w U - s • BoundaryWords.inserted D i N w' U ∈
      LatticeDag.Exchange.null ((massless tr).size i N) := by
    have e : ∀ p l U, BoundaryWords.inserted D i N (p :: l) U = fieldAt D i N p U * BoundaryWords.inserted D i N l U := fun p l U => by
      simp only [BoundaryWords.inserted, List.map_cons, List.prod_cons,Pi.mul_apply]
    induction hp with
    | nil => exact ⟨1, norm_one, fun U => by rw [one_smul, sub_self]; exact zero_mem _⟩
    | cons p _ ih =>
      obtain ⟨s, hs, h⟩ := ih fun q hq => hw q (by simp [hq])
      refine ⟨s, hs, fun U => ?_⟩
      rw [e, e, ← mul_smul_comm, ← mul_sub]
      exact LatticeDag.Exchange.null_mul_left (h U) _
    | swap p q l =>
      obtain ⟨a, ha⟩ := ordered_par hC (hw q (by simp))
      obtain ⟨b, hb⟩ := ordered_par hC (hw p (by simp))
      obtain ⟨s, hs, h⟩ := LatticeDag.Exchange.exchange (n := (massless tr).size i N) a b
      refine ⟨s, hs, fun U => ?_⟩
      rw [e, e, e, e, ← mul_assoc, ← mul_assoc, ← smul_mul_assoc, ← sub_mul]
      exact LatticeDag.Exchange.null_mul_right (h _ (ha i N q.2 U) _ (hb i N p.2 U)) _
    | trans h1 _ ih1 ih2 =>
      obtain ⟨s, hs, h⟩ := ih1 hw
      obtain ⟨s', hs', h'⟩ := ih2 fun q hq => hw q (h1.mem_iff.2 hq)
      refine ⟨s * s', by rw [norm_mul, hs, hs', one_mul], fun U => ?_⟩
      convert add_mem (h U) (Submodule.smul_mem _ s (h' U)) using 1
      rw [smul_sub, smul_smul]; abel
  obtain ⟨s, hs, h⟩ := key
  rw [read_insert,read_insert]
  rw [LatticeDag.Exchange.expect_of_null h, norm_mul, hs, one_mul]

#print axioms MassBridge.ordered_par
#print axioms MassBridge.mass_perm

end MassBridge
end
