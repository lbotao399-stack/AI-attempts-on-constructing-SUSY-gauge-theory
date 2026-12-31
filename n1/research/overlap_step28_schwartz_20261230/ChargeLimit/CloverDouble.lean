import ChargeLimit.CloverRotate
import Paper.Wilson

/-! The signed lattice action intertwines the actual two-link restriction. -/
noncomputable section
open Paper Matrix MeasureTheory
namespace ChargeLimit.Clover
variable {N : ℕ+} {x y : Lattice N} {U : GaugeField N} {i j : Fin 4} {s t : Bool}
open ChargeLimit.Finite

lemma site_back (x : Lattice N) (i : Fin 4) :
    fineSite (x - unitStep i) = fineSite x - unitStep i - unitStep i := by
  rw [eq_sub_iff_add_eq,eq_sub_iff_add_eq,← site_twice,sub_add_cancel]

theorem double_link (U : GaugeField (N*2)) (x : Lattice N) (i : Fin 4) (s : Bool) :
    link (fermionLinks U) x i s =
      link U (fineSite x) i s * link U (fineSite x + step i s) i s := by
  cases s
  · rfl
  simp only [link,if_true,fermionLinks,site_back,sub_add_cancel,_root_.mul_inv_rev,step]
  rw [← sub_eq_add_neg]

theorem Axes.fermion_pull (R : Axes) (U : GaugeField (N*2)) :
    fermionLinks (R.pull U) = fun e =>
      link (fermionLinks U) (R.coarse e.1) (R.perm e.2) (R.rev e.2) := by
  funext ⟨x,i⟩
  change link (fermionLinks (R.pull U)) x i false = link _ _ _ _
  simp only [double_link,R.link_pull,R.fine_add,R.fine_step,R.odd,Bool.false_xor]

end ChargeLimit.Clover
