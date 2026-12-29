import XuGap.ActualStationaryOriginalSignedRealWord948
import XuGap.ActualStationaryUnitaryWordTaylor948

/-! Actual original real stationary signed path. The true curve on
each literal link, including reversed adjoint at shifted endpoint,
supplies the uniform polynomial cubic estimate for this exact word. -/
noncomputable section
namespace XuGap.ActualStationaryOriginalSignedTaylor948
open Set
open XuGap.NativePTransitions947
open XuGap.ActualMagneticSignedPaths XuGap.ActualMagneticPathTransport
open XuGap.ActualStationaryUnitaryWordDerivs948
open XuGap.ActualStationaryOriginalSignedRealWord948
open XuGap.ActualStationaryUnitaryWordTaylor948
variable {A:Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A]
    [StarRing A] [NormedStarGroup A] [StarModule ℝ A]

omit [NormOneClass A] [StarRing A] [NormedStarGroup A] [StarModule ℝ A] in
theorem word_smooth (p:List (LinkJet (A:=A))) (r:ℝ)
    (h:∀ e∈p,ContDiffOn ℝ 3 e.f (Icc 0 r)):ContDiffOn ℝ 3 (word p) (Icc 0 r):=by
  induction p with
  | nil=>simpa [word] using (contDiffOn_const : ContDiffOn ℝ 3 (fun _ :ℝ=> (1:A)) (Icc 0 r))
  | cons e p ih=>exact (h e (by simp)).mul (ih (fun a ha=>h a (by simp [ha])))

theorem original_path_remainder (F:Site→Fin 4→LinkJet (A:=A)) (x:Site) (p:List Step)
    (r M:ℝ) (hr:0<r) (hM:0≤M)
    (hSmooth:∀ y s,ContDiffOn ℝ 3 (signedJet F y s).f (Icc 0 r))
    (h:∀ t∈Icc 0 r,∀ y i,HasDerivAt (F y i).f ((F y i).d1 t) t)
    (h1:∀ t∈Icc 0 r,∀ y i,HasDerivAt (F y i).d1 ((F y i).d2 t) t)
    (h2:∀ t∈Icc 0 r,∀ y i,HasDerivAt (F y i).d2 ((F y i).d3 t) t)
    (hf:∀ t∈Icc 0 r,∀ y i,‖(F y i).f t‖≤1)
    (hd1:∀ t∈Icc 0 r,∀ y i,‖(F y i).d1 t‖≤M)
    (hd2:∀ t∈Icc 0 r,∀ y i,‖(F y i).d2 t‖≤M^2)
    (hd3:∀ t∈Icc 0 r,∀ y i,‖(F y i).d3 t‖≤M^3)
    (t:ℝ) (ht:t∈Icc 0 r):
    let J:=actualJets F x p
    ‖pathTransport stepVector (fun y s=>(signedJet F y s).f t) x p-
      (word J 0+t • first J 0+(t^2/2) • second J 0)‖≤((p.length:ℝ)*M)^3*t^3/2 :=by
  let J:=actualJets F x p
  have hmem (e:LinkJet (A:=A)) (he:e∈J):∃ y s,e=signedJet F y s:=by
    unfold J actualJets at he
    obtain ⟨q,_,hq⟩:=List.mem_map.mp he
    exact ⟨q.1,q.2,hq.symm⟩
  have hS:ContDiffOn ℝ 3 (word J) (Icc 0 r):=word_smooth J r (by
    intro e he;obtain ⟨y,s,rfl⟩:=hmem e he;exact hSmooth y s)
  have H (z:ℝ) (hz:z∈Icc 0 r) (e:LinkJet (A:=A)) (he:e∈J):
      HasDerivAt e.f (e.d1 z) z ∧ HasDerivAt e.d1 (e.d2 z) z ∧ HasDerivAt e.d2 (e.d3 z) z:=by
    obtain ⟨y,s,rfl⟩:=hmem e he
    exact signed_derivs F y s z (h z hz) (h1 z hz) (h2 z hz)
  have B (z:ℝ) (hz:z∈Icc 0 r) (e:LinkJet (A:=A)) (he:e∈J):
      ‖e.f z‖≤1 ∧ ‖e.d1 z‖≤M ∧ ‖e.d2 z‖≤M^2 ∧ ‖e.d3 z‖≤M^3:=by
    obtain ⟨y,s,rfl⟩:=hmem e he
    exact signed_norms F y s z M (hf z hz) (hd1 z hz) (hd2 z hz) (hd3 z hz)
  have hh:=actual_word_remainder J r M hr hM hS (fun z hz e he=>(H z hz e he).1)
    (fun z hz e he=>(H z hz e he).2.1) (fun z hz e he=>(H z hz e he).2.2)
    (fun z hz e he=>(B z hz e he).1) (fun z hz e he=>(B z hz e he).2.1)
    (fun z hz e he=>(B z hz e he).2.2.1) (fun z hz e he=>(B z hz e he).2.2.2) t ht
  change ‖word (actualJets F x p) t-(word J 0+t • first J 0+(t^2/2) • second J 0)‖≤_ at hh
  rw [actual_word] at hh
  have hl:J.length=p.length:=actual_length F x p
  rwa [hl] at hh

end XuGap.ActualStationaryOriginalSignedTaylor948
end
#print axioms XuGap.ActualStationaryOriginalSignedTaylor948.word_smooth
#print axioms XuGap.ActualStationaryOriginalSignedTaylor948.original_path_remainder
