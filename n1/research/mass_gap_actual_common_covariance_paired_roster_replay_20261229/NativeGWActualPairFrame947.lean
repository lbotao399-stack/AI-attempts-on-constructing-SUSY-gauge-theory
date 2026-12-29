import XuGap.NativeGWActualPairedRank947
import XuGap.NativeGWFieldJEuc947
import XuGap.NativeActualPairSiteKernel947
namespace XuGap.NativeGWActualPairFrame947
noncomputable section
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 1000000
open scoped BigOperators Matrix InnerProductSpace
open XuGap.NativeGWActualPairedKernel947 XuGap.NativeGWFieldAntiunitary947
open XuGap.NativeGWActualAntiunitary947 XuGap.NativeActualEucFieldCore947
open XuGap.NativeActualPairSiteKernel947 XuGap.ActualU2QuaternionicBasis
open XuGap.NativeGWMatrixProjection947 XuGap.NativeReflectedGrid947 XuGap.ActualNativeQColor
open XuGap.ActualNativePhysicalSignMatrix XuGap.ActualNativePhysicalSignJ
open XuGap.ActualNativeQuaternionicMatrix XuGap.ActualNativeColorReality

/-- The actual two paired kernel lines in the same raw site/color/spin
Hilbert space. No abstract rank-four frame or arbitrary point cap
is substituted for the original occupied kernel. -/
theorem actual_pair_frame_mass_cap (n:ℕ) [NeZero n]
    (F:Matrix (FullIndex n) (FullIndex n) ℂ) (hF:jReal (jMatrix n) F)
    (hRank:Module.finrank ℂ (kernel n F)=4) (C h:ℝ)
    (hcap:∀ z∈kernel n F,‖z‖=1→∀ x:Grid n,‖(fieldHilbertEuc n).symm z x‖≤C*h^2):
    ∃ u v:PiLp 2 (fun _:Grid n=>SC),
      GoodPairs (@nativeJ n _) (kernel n F)
        [(fieldHilbertEuc n u,-nativeJ (fieldHilbertEuc n u)),
         (fieldHilbertEuc n v,-nativeJ (fieldHilbertEuc n v))] ∧
      (∀ x y,0≤actualSitePairKernel u v x y ∧ actualSitePairKernel u v x y≤4*C^4*h^8) ∧
      (∑ x:Grid n,∑ y:Grid n,actualSitePairKernel u v x y)=2:=by
  letI : InnerProductSpace ℂ (Euc (FullIndex n)) := PiLp.innerProductSpace (fun _ : FullIndex n => ℂ)
  letI : InnerProductSpace ℂ XuGap.MagneticSpin947.Spin := PiLp.innerProductSpace (fun _ : Fin 4 => ℂ)
  letI : InnerProductSpace ℂ SC := PiLp.innerProductSpace (fun _ : Fin 3 => XuGap.MagneticSpin947.Spin)
  letI : InnerProductSpace ℂ (PiLp 2 (fun _ : Grid n=>SC)) := PiLp.innerProductSpace (fun _ : Grid n=>SC)
  obtain ⟨L,hL,hLen⟩:=actual_rank4_paired_kernel n F hF hRank
  rcases L with _|⟨a,L⟩
  · simp at hLen
  rcases L with _|⟨b,L⟩
  · simp at hLen
  have hnil:L=[]:=List.length_eq_zero_iff.mp (by simpa using hLen)
  subst L
  have ha:=hL.1 a (by simp)
  have hb:=hL.1 b (by simp)
  have hab:⟪a.1,b.1⟫_ℂ=0 ∧ ⟪a.1,b.2⟫_ℂ=0 ∧ ⟪a.2,b.1⟫_ℂ=0 ∧ ⟪a.2,b.2⟫_ℂ=0:=
    (List.pairwise_cons.mp hL.2.1).1 b (by simp)
  have han:‖a.1‖=1:=by
    have hc:=congrArg Complex.re ha.2.2.2.1
    change RCLike.re ⟪a.1,a.1⟫_ℂ = Complex.re 1 at hc
    rw [←norm_sq_eq_re_inner,Complex.one_re] at hc
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hc)
  have hbn:‖b.1‖=1:=by
    have hc:=congrArg Complex.re hb.2.2.2.1
    change RCLike.re ⟪b.1,b.1⟫_ℂ = Complex.re 1 at hc
    rw [←norm_sq_eq_re_inner,Complex.one_re] at hc
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hc)
  let u:PiLp 2 (fun _:Grid n=>SC):=(fieldHilbertEuc n).symm a.1
  let v:PiLp 2 (fun _:Grid n=>SC):=(fieldHilbertEuc n).symm b.1
  have hu:fieldHilbertEuc n u=a.1:=(fieldHilbertEuc n).apply_symm_apply _
  have hv:fieldHilbertEuc n v=b.1:=(fieldHilbertEuc n).apply_symm_apply _
  have hun:‖u‖=1:=by
    rw [←(fieldHilbertEuc n).norm_map u,hu,han]
  have hvn:‖v‖=1:=by
    rw [←(fieldHilbertEuc n).norm_map v,hv,hbn]
  have huvc:⟪u,v⟫_ℂ=0:=by rw [←(fieldHilbertEuc n).inner_map_map,hu,hv,hab.1]
  have habJ:⟪a.1,nativeJ b.1⟫_ℂ=0:=by
    have hh:=hab.2.1
    rw [hb.2.2.1,inner_neg_right,neg_eq_zero] at hh
    exact hh
  have huvJ:⟪u,fieldJ v⟫_ℂ=0:=by
    rw [←(fieldHilbertEuc n).inner_map_map,hu,←nativeJ_field,hv,habJ]
  rw [PiLp.inner_apply] at huvJ
  refine ⟨u,v,?_,fun x y=>⟨actualSitePair_nonnegative u v x y,?_⟩,
    actualSitePair_total u v hun hvn huvc huvJ⟩
  · rw [hu,hv,←ha.2.2.1,←hb.2.2.1]
    simpa using hL
  · exact actualSitePair_cap u v C h (hcap _ ha.1 han) (hcap _ hb.1 hbn) x y

end
end XuGap.NativeGWActualPairFrame947
#print axioms XuGap.NativeGWActualPairFrame947.actual_pair_frame_mass_cap
