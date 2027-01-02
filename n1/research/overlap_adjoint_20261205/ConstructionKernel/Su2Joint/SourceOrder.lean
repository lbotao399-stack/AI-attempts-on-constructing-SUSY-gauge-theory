import Su2Joint.SourceHit

/-! Every ordered list of extractions, including repeated rows, has precisely the left-source sign of the original Berezin convention. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable {J : Type} [DecidableEq J]

theorem erase_tags (f : J → Test (Slot n)) (L : List J) (p : Bra (Slot n)) :
    coefficient (Slot n) [] (supplied f L p) = p := by
  have h (j : J) : ExteriorAlgebra.map (spin (Slot n) J) (insertionFactor f j) = 1 := by
    rw [insertionFactor,map_add,map_one,map_mul,
      show ExteriorAlgebra.map (spin (Slot n) J) (gen (tagRows _ _ (Pi.single j 1))) =
        gen (0:Test (Slot n)) from ExteriorAlgebra.map_apply_ι _ _,gen,map_zero,zero_mul,add_zero]
  have hg : ExteriorAlgebra.map (spin (Slot n) J) (generate f L) = 1 := by
    induction L with
    | nil => simp [generate]
    | cons j L ih => rw [generate_cons,map_mul,h,ih,mul_one]
  rw [supplied,coefficient,AlgHom.toLinearMap_apply,map_mul,hg,one_mul,← AlgHom.comp_apply,
    ExteriorAlgebra.map_comp_map,
    show (spin (Slot n) J).comp (physicalRows (Slot n) J) = LinearMap.id from rfl,
    ExteriorAlgebra.map_id]
  rfl

theorem sign_step (k : ℕ) : (k+1)*((k+1)-1)/2 = k*(k-1)/2 + k := by
  have h : (k+1)*((k+1)-1) = k*(k-1) + 2*k := by
    cases k with
    | zero => rfl
    | succ k =>
      rw [Nat.add_sub_cancel,Nat.succ_sub_one]
      ring
  omega

theorem supplied_order (f : J → Test (Slot n)) (L : List J) (h : L.Nodup)
    {k : ℕ} (q : Fin k → J) (hq : ∀ j, q j ∈ L) (p : Bra (Slot n)) :
    coefficient (Slot n) (List.ofFn q) (supplied f L p) =
      ((-1:ℂ)^(k*(k-1)/2)) • (blade (f ∘ q) * p) := by
  induction k generalizing p with
  | zero => rw [List.ofFn_zero,erase_tags,blade_nil,one_mul]; simp
  | succ k ih =>
    rw [List.ofFn_succ,coefficient_step,supplied_hit _ _ h _ (hq 0),
      ih (fun j : Fin k => q j.succ) (fun j => hq _),← mul_assoc,
      last_letter,blade_grade,mul_smul_comm,smul_mul_assoc,smul_smul,
      sign_step,pow_add,blade_head]
    rfl

end XuGap.Su2Construction.Joint
end
