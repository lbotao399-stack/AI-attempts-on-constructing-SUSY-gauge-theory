import LatticeGap.Checks.NotZero
import GoT.Lib.Labels

/-! Reverse the word and take the time-reflected adjoint of every
entry. The measure is ordinary product volume, with no factorial. -/

noncomputable section
open Filter MeasureTheory GoT LatticeGap
open scoped ComplexConjugate InnerProductSpace Topology
namespace PhysicalSector
variable {k : ℕ}

def Later (f : Fin k → Test) : Prop :=
  TimeOrdered f ∧ ∀ j, ∀ x ∈ tsupport (f j), 0 < x 0

def reflected {α : Type} (op : α → α) (V : Fin k → α) : Fin (k+k) → α :=
  Fin.append (fun j => op (V j.rev)) V

theorem reflected_at {α : Type} (op : α → α) (V : Fin k → α) (j : Fin k) :
    reflected op V (j.castAdd k) = op (V j.rev) ∧
    reflected op V (Fin.natAdd k j) = V j := by
  simp only [reflected, Fin.append_left, Fin.append_right, and_self]

def adjoint (f : Test) : Test := Zero.rf (GoT.cj f)

theorem adjoint_support {f : Test} {x : E4} (hx : x ∈ tsupport (adjoint f)) :
    Zero.refl x ∈ tsupport f := by
  have e : Function.support (GoT.cj f) = Function.support f := by
    ext y
    simp [Function.mem_support, GoT.cj_apply]
  have h := Zero.rf_supp (f := GoT.cj f) hx
  simpa only [tsupport, e] using h

theorem adjoint_compact {f : Test} (hf : HasCompactSupport f) : HasCompactSupport (adjoint f) := by
  apply Zero.rf_compact
  have e : Function.support (GoT.cj f) = Function.support f := by
    ext y
    simp [Function.mem_support, GoT.cj_apply]
  simpa only [HasCompactSupport, tsupport, e] using hf

theorem reflected_ordered {f : Fin k → Test} (hf : Later f) : TimeOrdered (reflected adjoint f) := by
  refine ⟨fun j => ?_, fun i j hij x hx y hy => ?_⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · rw [(reflected_at _ _ _).1]
      exact adjoint_compact (hf.1.1 _)
    · rw [(reflected_at _ _ _).2]
      exact hf.1.1 _
  · induction i using Fin.addCases with
    | left i =>
      rw [(reflected_at _ _ _).1] at hx
      have rx := adjoint_support hx
      induction j using Fin.addCases with
      | left j =>
        rw [(reflected_at _ _ _).1] at hy
        have lt := hf.1.2 j.rev i.rev (Fin.rev_lt_rev.mpr (by simpa using hij))
          _ (adjoint_support hy) _ rx
        simpa [Zero.refl_apply] using lt
      | right j =>
        rw [(reflected_at _ _ _).2] at hy
        have neg := hf.2 _ _ rx
        simp only [Zero.refl_apply, if_pos rfl] at neg
        exact lt_trans (neg_pos.mp neg) (hf.2 _ _ hy)
    | right i =>
      rw [(reflected_at _ _ _).2] at hx
      induction j using Fin.addCases with
      | left j =>
        change k + i.val < j.val at hij
        omega
      | right j =>
        rw [(reflected_at _ _ _).2] at hy
        exact hf.1.2 i j (by simpa using hij) _ hx _ hy

theorem integral_reflected (F : (Fin (k+k) → E4) → ℂ) :
    (∫ z, F z) = ∫ p : (Fin k → E4) × (Fin k → E4),
      F (Fin.append (fun j => Zero.refl (p.1 j.rev)) p.2) := by
  let a := MeasurableEquiv.arrowCongr' (@Fin.revPerm k) Zero.refl.toMeasurableEquiv
  let b := MeasurableEquiv.prodCongr a (MeasurableEquiv.refl (Fin k → E4))
  let c := (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin k => E4)).symm
  let d := MeasurableEquiv.arrowCongr' (finSumFinEquiv (m := k) (n := k))
    (MeasurableEquiv.refl E4)
  have ha : MeasurePreserving a :=
    volume_preserving_arrowCongr' Fin.revPerm _ Zero.refl.measurePreserving
  have hb : MeasurePreserving b := ha.prod (MeasurePreserving.id _)
  have hc : MeasurePreserving c := volume_measurePreserving_sumPiEquivProdPi_symm _
  have hd : MeasurePreserving d :=
    volume_preserving_arrowCongr' finSumFinEquiv _ (MeasurePreserving.id _)
  have he : MeasurePreserving ((b.trans c).trans d) := hd.comp (hc.comp hb)
  rw [← he.integral_comp']
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  refine congrArg F ?_
  funext j
  change c (b p) (finSumFinEquiv.symm j) = _
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · rw [finSumFinEquiv_symm_apply_castAdd, Fin.append_left]; rfl
  · rw [finSumFinEquiv_symm_apply_natAdd, Fin.append_right]; rfl

theorem product_reflected (f : Fin k → Test) (x y : Fin k → E4) :
    (∏ j, reflected adjoint f j (Fin.append (fun i => Zero.refl (x i.rev)) y j)) =
      conj (∏ j, f j (x j)) * ∏ j, f j (y j) := by
  rw [Fin.prod_univ_add, map_prod]
  simp only [reflected, Fin.append_left, Fin.append_right, adjoint, Zero.rf_apply,
    GoT.cj_apply, Zero.refl_refl]
  exact congrArg (fun z => z * ∏ j, f j (y j))
    (Equiv.prod_comp Fin.revPerm (fun j => conj (f j (x j))))

theorem euclid_reflected (x y : Fin k → E4) :
    euclid (Fin.append (fun i => Zero.refl (x i.rev)) y) =
      Fin.append (fun i μ => conj (euclid x i.rev μ)) (euclid y) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> funext μ <;>
    simp only [euclid, Fin.append_left, Fin.append_right, Zero.refl_apply]
  split_ifs <;> simp

#print axioms PhysicalSector.Later
#print axioms PhysicalSector.reflected
#print axioms PhysicalSector.reflected_at
#print axioms PhysicalSector.adjoint
#print axioms PhysicalSector.adjoint_support
#print axioms PhysicalSector.adjoint_compact
#print axioms PhysicalSector.reflected_ordered
#print axioms PhysicalSector.integral_reflected
#print axioms PhysicalSector.product_reflected
#print axioms PhysicalSector.euclid_reflected
end PhysicalSector
