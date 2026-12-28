import XuGap.ContinuumSector
import XuGap.LorentzDomain
noncomputable section
namespace XuGap
variable {H L:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 [Group L] [TopologicalSpace L] {S:JointSpectrum H} (A:LorentzAction S L)
theorem actualLorentz_cut_fixed (a:L) {K E:ℝ} (hK:0≤K)
    (h:EnergyLipschitz (A.momentum a) K) (v:H):
    S.cut (K*E) ((A.motion a).W (S.cut E v))=(A.motion a).W (S.cut E v):=by
  let g:=A.momentum a
  let W:=(A.motion a).W
  have hb:BoundedSymbol (energySymbol (K*E) ∘ g):=
    ⟨(energySymbol_bounded _).1.comp (A.motion a).continuous.measurable,1,
      fun p=>by change ‖energySymbol (K*E) (g p)‖≤1;unfold energySymbol;split <;> simp⟩
  change S.read (energySymbol (K*E)) (W (S.read (energySymbol E) v))=_
  rw [(A.motion a).implement _ (energySymbol_bounded _)]
  change W ((S.read (energySymbol (K*E) ∘ g)*S.read (energySymbol E)) v)=_
  rw [←S.mul hb (energySymbol_bounded E)]
  have he:S.read (fun p=>(energySymbol (K*E) ∘ g) p*energySymbol E p)=S.read (energySymbol E):=by
    apply S.congr (hb.product (energySymbol_bounded E)) (energySymbol_bounded E)
    intro p hp
    by_cases hE:p.1≤E
    · have hG:(g p).1≤K*E:=(h p hp).trans (mul_le_mul_of_nonneg_left hE hK)
      simp [Function.comp_apply,energySymbol,hE,hG]
    · simp [energySymbol,hE]
  rw [he]
  rfl
#print axioms XuGap.actualLorentz_cut_fixed
end XuGap
