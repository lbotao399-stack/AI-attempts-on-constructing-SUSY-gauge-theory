import MassLift.Target
import MassLift.Testing

/-! The two mass readings and a source at an arbitrary first slot. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit
open LatticeGap.Xi (Auxiliary SepA tests corrA plusRaw plusSmear plusA PlusInA)
open XuGap.ActualFiniteSU2OverlapU01
variable {tr : Trajectory} {P : Programme} {X : Auxiliary P}

def front (R : Renormalization tr) (i N : ℕ) (f : Test) (w : Word) : Label →ₗ[ℂ] ℂ :=
  slot R i N (Fin.cons (0 : Label) (fun j => (w.get j).1))
    (Fin.cons f fun j => (w.get j).2) 0

theorem front_apply (R : Renormalization tr) (i N : ℕ) (f : Test) (w : Word) (V : Label) :
    front R i N f w V = corrA R i N ((V,f) :: w) := by
  let U : Fin (w.length + 1) → Label := Fin.cons 0 fun j => (w.get j).1
  let g : Fin (w.length + 1) → Test := Fin.cons f fun j => (w.get j).2
  change R.corr i N (Function.update U 0 V) g = _
  rw [← LatticeDag.Xi.corrA_ofFn]
  congr 1
  rw [List.ofFn_succ]
  simp only [U, g, Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _),
    Fin.cons_zero, Fin.cons_succ]
  exact congrArg (List.cons (V, f)) (List.ofFn_get w)

theorem expect_eq {n : ℕ} [NeZero n] {β m : ℝ} {F G : Config n → Obs n}
    (h : ∀ U, F U - G U ∈ Exchange.null n) : expect β m F = expect β m G := by
  have e : expect β m F = (1 : ℂ) * expect β m G :=
    Exchange.expect_of_null fun U => by rw [one_smul]; exact h U
  rwa [one_mul] at e

theorem front_kernel (R : Renormalization tr) (i N : ℕ) (V : Third)
    (hv : leading R i N V = 0) (f : Test) (w : Word) : front R i N f w V.val = 0 := by
  rw [front_apply, corrA]
  have he : (expect (tr.β i N) (tr.m i N)
      fun U => (List.map (fun p : Mark => R.field i N p.1 p.2 U) ((V.val,f) :: w)).prod) =
      (0 : ℂ) * expect (tr.β i N) (tr.m i N) (fun _ => 0) :=
    Exchange.expect_of_null (n := tr.size i N) fun U => by
      rw [zero_smul, sub_zero, List.map_cons, List.prod_cons]
      exact Exchange.null_mul_right (kernel_read R i N V hv f U) _
  rwa [zero_mul] at he

theorem front_goal (R : Renormalization tr) (i N : ℕ) (V : Third)
    (hv : leading R i N V = goal X i N) (f : Test) (w : Word) :
    front R i N f w V.val = expect (tr.β i N) (tr.m i N) (fun U =>
      centeredAt tr i N (targetRaw X i N) f U * (w.map fun p =>
        R.field i N p.1 p.2 U).prod) := by
  rw [front_apply, corrA]
  apply expect_eq
  intro U
  rw [List.map_cons, List.prod_cons, ← sub_mul]
  exact Exchange.null_mul_right (leading_read R i N V (target_mem X i N) hv f U) _

theorem back_kernel (R : Renormalization tr) (i N : ℕ) (V : Third)
    (hv : leading R i N V = 0) (j : Probe) : back R i N j V.val = 0 := by
  rw [back_apply, Renormalization.corr]
  simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    Matrix.cons_val_zero, Matrix.cons_val_succ]
  have he := Exchange.expect_of_null (n := tr.size i N) (β := tr.β i N) (m := tr.m i N)
    (A := fun U => R.field i N j.W j.f U * R.field i N V.val j.g U) (B := fun _ => 0)
    (s := 0) fun U => by
      rw [zero_smul, sub_zero]
      exact Exchange.null_mul_left (kernel_read R i N V hv j.g U) _
  rwa [zero_mul] at he

#print axioms MassLift.front
#print axioms MassLift.front_apply
#print axioms MassLift.expect_eq
#print axioms MassLift.front_kernel
#print axioms MassLift.front_goal
#print axioms MassLift.back_kernel

end MassLift
end
