import OriginalFields.Translations

/-! The antiperiodic half-period swap and the ordinary middle entries. -/
noncomputable section
namespace OriginalFields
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
open TimeForms
variable {σ : Trajectory} {T : Renormalization σ} {s t M : ℝ}
variable {𝓐 : Finset Label} {z₀ : MassLift.Scalar}

theorem period_swap (R : Renormalization tr) (N : ℕ) (d : ℤ) (hu : box tr i u) (hv : box tr i v)
    (hu' : box tr i (stepWord (latticeVec tr N (ray d)) u))
    (hv' : box tr i (stepWord (latticeVec tr N (ray (d + tr.size i N))) v)) :
    Xi.corrA R i N (stepWord (latticeVec tr N (ray d)) u ++
      stepWord (latticeVec tr N (ray (d + tr.size i N))) v) = Xi.corrA R i N (v ++ u) := by
  have h (w w' : Word) : plainProduct R i N (w ++ w') =
      fun U => plainProduct R i N w U * plainProduct R i N w' U := by
    simp only [plainProduct,List.map_append,List.prod_append]
    rfl
  rw [plain_read,plain_read,h,h]
  refine Eq.trans ?_ (mirror_expect _ _ d (plainProduct R i N u) (plainProduct R i N v))
  congr 1
  funext U
  rw [step_ordinary R N _ hu hu' U,step_ordinary R N _ hv hv' U]

theorem half_swap (R : Renormalization tr) {L : ℝ} (hl : tr.side i / 2 = L)
    (h : fits tr N L) (a : box tr i u) (b : box tr i v)
    (a' : box tr i (pushed (-L) u)) (b' : box tr i (pushed L v)) :
    Xi.corrA R i N (pushed (-L) u ++ pushed L v) = Xi.corrA R i N (v ++ u) := by
  obtain ⟨d,hd⟩ := fits_neg h
  have e : tr.a N * ((d + tr.size i N : ℤ) : ℝ) = L := by
    have ht : (tr.size i N : ℝ) * tr.a N = tr.side i := tr.lattice_side i N
    push_cast
    linarith
  have q := period_swap R N d a b
  rw [vec_ray,vec_ray,e,hd] at q
  exact q a' b'

theorem swap_end (D : Notes tr) {L : ℝ}
    (hl : tr.side i / 2 = L) (h : fits tr N L)
    (b : box tr i (pushed s w)) (a : box tr i (pushed (s-L) w)) :
    Xi.corrA D.R i N (front D w s) = Xi.corrA D.R i N (back D w (L-s)) := by
  have e : pushed L (pushed (-s) (reflW D.θ 0 w)) =
      pushed (L-s) (reflW D.θ 0 w) := by rw [pushed_add,sub_eq_add_neg]
  have f : pushed (-L) (pushed s w) = pushed (-(L-s)) w := by
    rw [pushed_add,show -L+s = -(L-s) by ring]
  have a' := box_neg D a
  rw [show -(s-L) = L-s by ring] at a'
  have y := half_swap D.R (L := L) (i := i) hl h b (box_neg D b)
  rw [e,f] at y
  rw [TimeForms.front,doubled,pushed_reflect,back]
  exact (y (by rw [neg_sub]; exact a) a').symm

theorem plain_middle (D : Notes tr) {d : ℝ} (h : fits tr N d)
    (a : box tr i (pushed (s-d) w)) (b : box tr i (pushed s w)) (e : box tr i (pushed (s+d) w)) :
    Xi.corrA D.R i N (cross D w (s-d) (s+d)) = Xi.corrA D.R i N (front D w s) ∧
    Xi.corrA D.R i N (cross D w (s+d) (s-d)) = Xi.corrA D.R i N (front D w s) := by
  have x := move_ordinary D.R (i := i) (N := N) h (box_cross D b b)
  have y := move_ordinary D.R (i := i) (N := N) (fits_neg h) (box_cross D b b)
  rw [push_cross] at x
  rw [push_cross,sub_neg_eq_add,← sub_eq_add_neg] at y
  exact ⟨x (box_cross D a e),y (box_cross D e a)⟩

#print axioms OriginalFields.period_swap
#print axioms OriginalFields.half_swap
#print axioms OriginalFields.swap_end
#print axioms OriginalFields.plain_middle

end OriginalFields
end
