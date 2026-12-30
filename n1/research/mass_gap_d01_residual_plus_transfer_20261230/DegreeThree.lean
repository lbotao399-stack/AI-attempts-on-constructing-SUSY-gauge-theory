import MassLift.Free

/-! Read the leading coefficient on the finite-dimensional space of labels. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open scoped ContDiff
open LatticeGap LatticeDag
open XuGap.ActualFiniteSU2OverlapU01
open GoT Module
abbrev Third := ↥(Label.dim 6)

def labelOf (Q : Raw) (hq : Q ∈ polyDim 6) : Third :=
  let h : classicalZero.mkQ Q ∈ labelsUpTo 6 := Submodule.mem_map_of_mem hq
  ⟨⟨classicalZero.mkQ Q, labelsUpTo_le 6 h⟩, h⟩

theorem label_eq {P Q : Raw} (hp : P ∈ polyDim 6) (hq : Q ∈ polyDim 6) :
    labelOf P hp = labelOf Q hq ↔ frozen.value P = frozen.value Q := by
  rw [← class_iff hp hq]
  exact ⟨fun h => congrArg (fun v : Third => v.val.val) h,
    fun h => Subtype.ext (Subtype.ext h)⟩

variable {tr : Trajectory}

theorem weight (R : Renormalization tr) (i N : ℕ) (V : Third) :
    R.ren i N V.val [] ∈ polyDim 6 :=
  R.ren_dim i N 6 _ V.property []

def leading (R : Renormalization tr) (i N : ℕ) : Module.End ℂ Third where
  toFun V := labelOf _ (weight R i N V)
  map_add' V W := by
    apply Subtype.ext
    apply Subtype.ext
    change classicalZero.mkQ (R.ren i N (V.val + W.val) []) =
      classicalZero.mkQ (R.ren i N V.val []) + classicalZero.mkQ (R.ren i N W.val [])
    rw [map_add, Finsupp.add_apply, map_add]
  map_smul' c V := by
    apply Subtype.ext
    apply Subtype.ext
    change classicalZero.mkQ (R.ren i N (c • V.val) []) =
      c • classicalZero.mkQ (R.ren i N V.val [])
    rw [map_smul, Finsupp.smul_apply, map_smul]

/-- The derivative slots vanish separately at dimension three. -/
def smearAt (tr : Trajectory) (i N : ℕ) (Q : Raw) (f : Test) (U : Config (tr.size i N)) :
    Obs (tr.size i N) :=
  ∑ x, (tr.a N ^ 4 : ℂ) • f (tr.pos i N x) • polyAt (tr.a N) U x Q

theorem smear_single (R : Renormalization tr) (i N : ℕ) (V : Third) (f : Test) :
    R.smear i N V.val f = smearAt tr i N (R.ren i N V.val []) f := by
  funext U
  unfold Renormalization.smear smearAt
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_lhs => rw [one_term R V.property]
  rw [Finsupp.sum_single_index (by simp)]
  rfl

def centeredAt (tr : Trajectory) (i N : ℕ) (Q : Raw) (f : Test)
    (U : Config (tr.size i N)) : Obs (tr.size i N) :=
  smearAt tr i N Q f U -
    algebraMap ℂ _ (expect (tr.β i N) (tr.m i N) (smearAt tr i N Q f))

theorem centered_equiv {n : ℕ} [NeZero n] (β m : ℝ) {u v : Config n → Obs n}
    (h : ∀ U, u U - v U ∈ Exchange.null n) (U : Config n) :
    (u U - algebraMap ℂ _ (expect β m u)) -
      (v U - algebraMap ℂ _ (expect β m v)) ∈ Exchange.null n := by
  have e : expect β m u = (1 : ℂ) * expect β m v :=
    Exchange.expect_of_null fun W => by rw [one_smul]; exact h W
  rw [one_mul] at e
  rw [e, sub_sub_sub_cancel_right]
  exact h U

theorem leading_read (R : Renormalization tr) (i N : ℕ) (V : Third)
    {Q : Raw} (hq : Q ∈ polyDim 6) (e : leading R i N V = labelOf Q hq)
    (f : Test) (U : Config (tr.size i N)) :
    R.field i N V.val f U - centeredAt tr i N Q f U ∈ Exchange.null _ := by
  have he := (label_eq (weight R i N V) hq).1 e
  rw [Renormalization.field, centeredAt, smear_single]
  apply centered_equiv
  intro W
  unfold smearAt
  rw [← Finset.sum_sub_distrib]
  apply Submodule.sum_mem
  intro x _
  rw [← smul_sub, ← smul_sub]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (replacement _ W x (weight R i N V) hq he))

theorem kernel_read (R : Renormalization tr) (i N : ℕ) (V : Third)
    (e : leading R i N V = 0) (f : Test) (U : Config (tr.size i N)) :
    R.field i N V.val f U ∈ Exchange.null _ := by
  have ze : labelOf 0 (zero_mem (polyDim 6)) = 0 :=
    Subtype.ext (Subtype.ext (map_zero classicalZero.mkQ))
  have k := leading_read R i N V (zero_mem _) (e.trans ze.symm) f U
  simpa [centeredAt, smearAt, expect] using k

#print axioms MassLift.Third
#print axioms MassLift.labelOf
#print axioms MassLift.label_eq
#print axioms MassLift.weight
#print axioms MassLift.leading
#print axioms MassLift.smearAt
#print axioms MassLift.smear_single
#print axioms MassLift.centeredAt
#print axioms MassLift.centered_equiv
#print axioms MassLift.leading_read
#print axioms MassLift.kernel_read

end MassLift
end
