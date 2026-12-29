import XuGap.FiniteSpinOrbit
import XuGap.DottedColumns

/-! Finite sums of the original spin monomials, with constant vectors in the target space. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate SchwartzMap
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 1800000
set_option maxRecDepth 5400

variable {G V : Type} [AddCommGroup V] [Module ℂ V]
    (M : G → Module.End ℂ WeylPair)

def spinWordSums (V : Type) [AddCommGroup V] [Module ℂ V] : Submodule ℂ (G → V) where
  carrier := {f | ∃ (n : ℕ) (w : Fin n → List SpinEntry) (a : Fin n → V),
    ∀ g, f g = ∑ i, spinMonomial (M g) (w i) • a i}
  zero_mem' := by
    exact ⟨0,Fin.elim0,Fin.elim0,fun _ => by simp⟩
  add_mem' := by
    rintro f h ⟨m,u,a,hu⟩ ⟨n,v,b,hv⟩
    refine ⟨m+n,Fin.append u v,Fin.append a b,fun g => ?_⟩
    rw [Pi.add_apply,hu,hv,Fin.sum_univ_add]
    simp only [Fin.append_left,Fin.append_right]
  smul_mem' := by
    rintro c f ⟨m,u,a,hu⟩
    refine ⟨m,u,fun i => c • a i,fun g => ?_⟩
    rw [Pi.smul_apply,hu,Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

theorem spinWordSums.single (w : List SpinEntry) (a : V) :
    (fun g => spinMonomial (M g) w • a) ∈ spinWordSums M V := by
  exact ⟨1,fun _ => w,fun _ => a,fun _ => by simp⟩

theorem spinWordSums.action {f : G → ℂ} {h : G → V}
    (hf : f ∈ spinWordSums M ℂ) (hh : h ∈ spinWordSums M V) :
    (fun g => f g • h g) ∈ spinWordSums M V := by
  obtain ⟨m,u,a,hu⟩ := hf
  obtain ⟨n,v,b,hv⟩ := hh
  let e : Fin m × Fin n ≃ Fin (m*n) := finProdFinEquiv
  refine ⟨m*n,fun i => u (e.symm i).1 ++ v (e.symm i).2,
    fun i => a (e.symm i).1 • b (e.symm i).2,fun g => ?_⟩
  dsimp only
  rw [hu,hv,← e.sum_comp,Fintype.sum_prod_type,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [e.symm_apply_apply,spinMonomial,List.map_append,List.prod_append,
    smul_eq_mul,smul_smul]
  rw [mul_right_comm]

theorem spinWordSums.powers {f : G → ℂ} (hf : f ∈ spinWordSums M ℂ) (n : ℕ) :
    (fun g => f g ^ n) ∈ spinWordSums M ℂ := by
  induction n with
  | zero => simpa only [pow_zero,spinMonomial,List.map_nil,List.prod_nil,one_smul]
      using spinWordSums.single M [] (1:ℂ)
  | succ n ih =>
    simp only [pow_succ]
    exact spinWordSums.action M ih hf

theorem spinWordSums.column (b : Bool) (u : WeylPair) (i : Fin 2) :
    (fun g => (if b then dottedMap (M g) else M g) u i) ∈ spinWordSums M ℂ := by
  have h := (spinWordSums M ℂ).add_mem
    (spinWordSums.single M [(b,0,i)] (u 0)) (spinWordSums.single M [(b,1,i)] (u 1))
  convert h using 1
  ext g
  conv_lhs => rw [← spinUnit_expansion u]
  cases b <;> simp [spinMonomial,spinEntry,mul_comm]

#print axioms XuGap.NativeSchwartz.spinWordSums
#print axioms XuGap.NativeSchwartz.spinWordSums.single
#print axioms XuGap.NativeSchwartz.spinWordSums.action
#print axioms XuGap.NativeSchwartz.spinWordSums.powers
#print axioms XuGap.NativeSchwartz.spinWordSums.column
end XuGap.NativeSchwartz
