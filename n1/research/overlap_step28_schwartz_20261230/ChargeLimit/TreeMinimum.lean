import ChargeLimit.TreeAction
import ChargeLimit.WhitneySchur

/-! The Schur value is attained among actual fine curves over a prescribed coarse curve. The quadratic limit precedes minimization. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tree
variable {N : ℕ+} {i j k : Fin 4} {x : Lattice N} {a b : Fin 3}

open Whitney (Sites Edges Faces curl down diff)
variable {U V : ℝ → GaugeField N} {A B : Links N} {u : ℝ → GaugeField (N*2)} {D : Links (N*2)}

def effective (A : Links N) := ∑ a, Whitney.schur (A a)

def Aligned (D : Links (N*2)) (A : Links N) :=
  ∀ a, curl (D a) = Whitney.minimizing N (A a)

def Feasible (U : ℝ → GaugeField N) (u : ℝ → GaugeField (N*2)) :=
  smooth u ∧ ∀ t, fermionLinks (u t) = U t

theorem least (h : block D = A) : effective A ≤ kinetic D :=
  Finset.sum_le_sum (fun a _ => Whitney.minimal (congrFun h a))

theorem aligned_iff (h : block D = A) : Aligned D A ↔ kinetic D = effective A := by
  have he (a : Fin 3) := Whitney.equality
    (show down (D a) = A a from congrFun h a)
  constructor
  · exact fun k => Finset.sum_congr rfl (fun a _ => (he a).mpr (k a))
  intro hk a
  apply (he a).mp
  exact (Finset.sum_eq_sum_iff_of_le
    (s:=Finset.univ) (f:=fun b => Whitney.schur (A b)) (g:=fun b => Whitney.energy (D b))
    (fun b _ => Whitney.minimal (congrFun h b))).mp hk.symm a (Finset.mem_univ _) |>.symm

theorem realizing (k : Tangent U A) :
    ∃ u D, Feasible U u ∧ Tangent u D ∧ Aligned D A ∧ HasCost u (effective A / 4) := by
  choose D hd hc using fun a => Whitney.attained (A a)
  have he : block D = A := funext hd
  obtain ⟨u,h,hp⟩ := (fiber k D).mp he
  refine ⟨u,D,⟨smooth_iff.mpr ⟨_,h,fun _ q => q.unique h⟩,hp⟩,h,hc,?_⟩
  rw [← (aligned_iff he).mp hc]
  exact h.cost

theorem minimum (k : Tangent U A) :
    IsLeast {r : ℝ | ∃ u, Feasible U u ∧ HasCost u r} (effective A / 4) := by
  obtain ⟨u,D,hu,_,_,he⟩ := realizing k
  refine ⟨⟨u,hu,he⟩,?_⟩
  rintro r ⟨w,⟨hs,hp⟩,hc⟩
  obtain ⟨E,h,_⟩ := smooth_iff.mp hs
  rw [cost_unique hc h.cost]
  exact div_le_div_of_nonneg_right (least ((fiber k E).mpr ⟨w,h,hp⟩)) (by norm_num)

end ChargeLimit.Tree
