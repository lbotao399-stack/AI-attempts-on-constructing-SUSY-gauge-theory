import TimeForms.Reality

/-! The other orientation at the seam, with the earlier block crossing to the left. -/
noncomputable section
namespace TimeForms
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
open LatticeDag.Symmetry LatticeDag.OneMap
variable {R : Renormalization tr} {y : ℕ → ℕ → Label → Test → ℂ}
variable {u v : Word} {p c : ℕ → ℕ} {B : ℕ → Schwinger} {S : Schwinger}
variable {G : Set Label}
open MassBridge
variable {o : FieldNodes.Ops} {P : FieldNodes.Points}
variable {n : ℕ} [NeZero n]

theorem mirror_expect (β m : ℝ) (d : ℤ) (X Y : Config n → Obs n) :
    expect β m (fun U => (roll n d).sub (X ((roll n d).cfg U)) *
        (roll n (d+n)).sub (Y ((roll n (d+n)).cfg U))) = expect β m (fun U => Y U * X U) := by
  rw [← (roll n d).expect_move β m (fun U => Y U * X U)]
  simp only [cfg_period,sub_period,map_mul]
  exact trace_expect β m (fun U => (roll n d).sub (X ((roll n d).cfg U)))
    (fun U => (roll n d).sub (Y ((roll n d).cfg U)))

theorem mirror_seam (R : Renormalization tr) (N : ℕ) (d : ℤ) (hu : box tr i u) (hv : box tr i v)
    (hu' : box tr i (stepWord (latticeVec tr N (ray d)) u))
    (hv' : box tr i (stepWord (latticeVec tr N (ray (d + tr.size i N))) v)) :
    corrAO R i N (stepWord (latticeVec tr N (ray d)) u ++
      stepWord (latticeVec tr N (ray (d + tr.size i N))) v) = corrAO R i N (v ++ u) := by
  have h (w w' : Word) : seqProduct R i N (w ++ w') =
      fun U => seqProduct R i N w U * seqProduct R i N w' U := by
    simp only [seqProduct,List.map_append,List.prod_append]
    rfl
  rw [seq_read,seq_read,h,h]
  refine Eq.trans ?_ (mirror_expect _ _ d (seqProduct R i N u) (seqProduct R i N v))
  congr 1
  funext U
  rw [step_product R N _ hu hu' U,step_product R N _ hv hv' U]

theorem mirror_half (R : Renormalization tr) {L : ℝ} (hl : tr.side i / 2 = L)
    (h : fits tr N L) (a : box tr i u) (b : box tr i v)
    (a' : box tr i (pushed (-L) u)) (b' : box tr i (pushed L v)) :
    corrAO R i N (pushed (-L) u ++ pushed L v) = corrAO R i N (v ++ u) := by
  obtain ⟨d,hd⟩ := fits_neg h
  have e : tr.a N * ((d + tr.size i N : ℤ) : ℝ) = L := by
    have ht : (tr.size i N : ℝ) * tr.a N = tr.side i := tr.lattice_side i N
    push_cast
    linarith
  have q := mirror_seam R N d a b
  rw [vec_ray,vec_ray,e,hd] at q
  exact q a' b'

#print axioms TimeForms.mirror_expect
#print axioms TimeForms.mirror_seam
#print axioms TimeForms.mirror_half

end TimeForms
end
