import XuGap.ActualLocalWordDensity
import XuGap.ActualSeminormRegular
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace
namespace XuGap
variable {H ι:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} (F:ContinuumFields S.resolution ι)
  (W Q Q' : Module.End ℂ S.resolution.smooth)
  (hWΩ:W F.vacuum=F.vacuum) (hQΩ:Q F.vacuum=0) (hQ'Ω:Q' F.vacuum=0)
  (hAtom:∀ A:F.fields univ,∃ (p:Bool) (B:Module.End ℂ S.resolution.smooth),
    (∀ x,W (A.val.act x)=B (W x)) ∧
    (∀ x,W (gradedDiff Q A.val.act p x)=gradedDiff Q' B p (W x)))
include hWΩ hQΩ hQ'Ω hAtom in
theorem actualCoreChargeIntertwines_word (w:List (F.fields univ)):
    Q' (W (F.word w))=W (Q (F.word w)):=by
  induction w with
  | nil=>simp [ContinuumFields.word,hWΩ,hQΩ,hQ'Ω]
  | cons A w ih=>
    obtain ⟨p,B,hW,hD⟩:=hAtom A
    change Q' (W (A.val.act (F.word w)))=W (Q (A.val.act (F.word w)))
    rw [hW]
    have h:=hD (F.word w)
    cases p
    · simp only [gradedDiff,if_false,Bool.false_eq_true,oddDiff,LinearMap.sub_apply,
        Module.End.mul_apply,map_sub] at h
      rw [ih,hW (Q (F.word w))] at h
      exact (sub_left_inj.mp h).symm
    · simp only [gradedDiff,if_true,LinearMap.add_apply,Module.End.mul_apply,map_add] at h
      rw [ih,hW (Q (F.word w))] at h
      exact (add_right_cancel h).symm
include hWΩ hQΩ hQ'Ω hAtom in
theorem actualCoreChargeIntertwines_generated (v:S.resolution.smooth) (hv:v∈F.generated):
    Q' (W v)=W (Q v):=by
  induction hv using Submodule.span_induction with
  | mem x hx=>
    obtain ⟨w,rfl⟩:=hx
    exact actualCoreChargeIntertwines_word F W Q Q' hWΩ hQΩ hQ'Ω hAtom w
  | zero=>simp
  | add x y _ _ hx hy=>simp only [map_add,hx,hy]
  | smul c x _ hx=>simp only [map_smul,hx]
include hWΩ hQΩ hQ'Ω hAtom in
theorem actualCoreChargeIntertwines_of_regular
    (hc:F.cyclic) (hW:ActualSeminormRegular S W)
    (hQ:ActualSeminormRegular S Q) (hQ':ActualSeminormRegular S Q')
    (v:S.resolution.smooth):Q' (W v)=W (Q v):=by
  let D:=Q'*W-W*Q
  have hD:ActualSeminormRegular S D:=by
    change ActualSeminormRegular S (Q'*W-W*Q)
    rw [sub_eq_add_neg,←neg_one_smul ℂ (W*Q)]
    exact (hQ'.mul S hW).add S ((hW.mul S hQ).smul S (-1))
  obtain ⟨n,C,hC,hb⟩:=hD 2
  obtain ⟨u,hu⟩:=hc v n
  have hz (j:ℕ):D (u j).val=0:=by
    change Q' (W (u j).val)-W (Q (u j).val)=0
    rw [actualCoreChargeIntertwines_generated F W Q Q' hWΩ hQΩ hQ'Ω hAtom
      _ (u j).property,sub_self]
  have hNorm (j:ℕ):‖D v‖≤(2*C)*S.resolution.pieces.p n ((u j).val-v):=by
    have hB:= (S.resolution.norm_bound (D ((u j).val-v))).trans
      (mul_le_mul_of_nonneg_left (hb ((u j).val-v)) (by norm_num))
    rw [map_sub,hz,zero_sub] at hB
    change ‖-(D v:H)‖≤_ at hB
    simpa only [norm_neg,mul_assoc] using hB
  have hzero:‖D v‖≤0:=by
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds (by simpa using hu.const_mul (2*C)) hNorm
  have hv:D v=0:=norm_eq_zero.mp (le_antisymm hzero (norm_nonneg _))
  change Q' (W v)-W (Q v)=0 at hv
  exact sub_eq_zero.mp hv
#print axioms XuGap.actualCoreChargeIntertwines_word
#print axioms XuGap.actualCoreChargeIntertwines_generated
#print axioms XuGap.actualCoreChargeIntertwines_of_regular
end XuGap
