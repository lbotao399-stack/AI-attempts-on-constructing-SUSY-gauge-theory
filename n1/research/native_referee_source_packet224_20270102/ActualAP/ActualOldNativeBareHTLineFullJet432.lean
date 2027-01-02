import ActualOldNativeBareShiftLineJetPrice432
import ActualOldNativeFiniteOpLineJetBound432
import ActualOldNativeDirectBareHTDSmooth432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix Matrix.Norms.L2Operator
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
local instance : NormedAlgebra ℝ Mat2 := NormedAlgebra.restrictScalars ℝ ℂ Mat2
variable {n:ℕ}[NeZero n]
local notation "E" => (Link n × Fin 3 → ℝ)
local notation "Uexp" => (fun (v:E) (e:Link n) => actualFrameExpGroup (fun c=>v (e,c)))
open ActualOldNativeFiniteOpLineJetBound432

theorem actualOldNativeBareShiftLineFullJet432(R B C:ℝ)
    (hB:0<B)(hC:0<C)
    (hFrame:∀(v u:Fin 3→ℝ)(s:Bool),‖v‖≤R→‖u‖≤1→
      ‖deriv (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤B ∧
      ‖iteratedDeriv 2 (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤C)
    (v u:E)(hv:‖v‖≤R)(hu:‖u‖≤1)(cut:NativeSite n)(μ:Fin 4):
    let K:=3*(4*(B+C+B^2))
    ActualOldNativeFiniteOpLineJetBound432 (fun t=>actualOldNativeBareCutShift432 cut (Uexp (v+t • u)) μ) 0 3 K K:=by
  dsimp only
  refine ⟨by norm_num,by positivity,by positivity,?_,?_,?_,?_⟩
  · intro i j
    exact (actualOldNativeDirectBareShiftSmooth432 cut μ i j).comp (by fun_prop)
  · simpa using actualOldNativeBareCutShiftPrice432 cut (Uexp v) μ
  · unfold actualOldNativeOpLineD1_432
    have h:=actualOldNativeBareShiftLineJetPrice432 R B C hB hC hFrame v u hv hu cut μ 1 (Or.inl rfl)
    dsimp only at h
    simpa only [iteratedDeriv_one] using h
  · exact actualOldNativeBareShiftLineJetPrice432 R B C hB hC hFrame v u hv hu cut μ 2 (Or.inr rfl)

theorem actualOldNativeBareHLineFullJet432(R B C:ℝ)
    (hB:0<B)(hC:0<C)
    (hFrame:∀(v u:Fin 3→ℝ)(s:Bool),‖v‖≤R→‖u‖≤1→
      ‖deriv (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤B ∧
      ‖iteratedDeriv 2 (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤C)
    (v u:E)(hv:‖v‖≤R)(hu:‖u‖≤1)(cut:NativeSite n):
    let K:=3*(4*(B+C+B^2))
    let D:=actualOldNativeSpinFiniteMass432 gradingSpin*(4*(K+actualOldNativeBareGammaMass432*K))
    ActualOldNativeFiniteOpLineJetBound432 (fun t=>actualOldNativeBareCutH432 cut (Uexp (v+t • u))) 0
      actualOldNativeBareHMass432 D D:=by
  let S:Fin 4→ℝ→Op n:=fun μ t=>actualOldNativeBareCutShift432 cut (Uexp (v+t • u)) μ
  let K:=3*(4*(B+C+B^2))
  let G:=actualOldNativeBareGammaMass432
  have hK:0≤K:=by dsimp [K];positivity
  have hG:0≤G:=actualOldNativeBareGammaMassNonneg432
  have hs(μ:Fin 4):ActualOldNativeFiniteOpLineJetBound432 (S μ) 0 3 K K:=
    actualOldNativeBareShiftLineFullJet432 R B C hB hC hFrame v u hv hu cut μ
  have hOne:ActualOldNativeFiniteOpLineJetBound432 (fun _=>1:ℝ→Op n) 0 1 0 0:=
    const _ _ _ (by norm_num) ActualOldNativeFiniteOpPrice432.one
  have hLap(μ:Fin 4):ActualOldNativeFiniteOpLineJetBound432
      (fun t=>1-(1/2:ℂ)•(S μ t+star (S μ t))) 0 4 K K:=by
    have h:=hOne.add (((hs μ).add (hs μ).adj).scale (-(1/2:ℂ)))
    convert h using 1
    · funext t;rw [sub_eq_add_neg,←neg_smul]
    · norm_num
    · norm_num
      ring
    · norm_num
      ring
  have hDiff(μ:Fin 4):ActualOldNativeFiniteOpLineJetBound432
      (fun t=>(1/2:ℂ)•(S μ t-star (S μ t))) 0 3 K K:=by
    have h:=((hs μ).add ((hs μ).adj.scale (-1))).scale (1/2)
    convert h using 1
    · funext t;rw [sub_eq_add_neg,neg_one_smul]
    · norm_num
    · norm_num
      ring
    · norm_num
      ring
  have hTerm(μ:Fin 4):ActualOldNativeFiniteOpLineJetBound432
      (fun t=>(1-(1/2:ℂ)•(S μ t+star (S μ t)))+liftSpin (gammaSpin μ)*((1/2:ℂ)•(S μ t-star (S μ t)))) 0
      (4+3*G) (K+G*K) (K+G*K):=by
    have hSp:ActualOldNativeFiniteOpLineJetBound432 (fun _=>liftSpin (n:=n) (gammaSpin μ)) 0 G 0 0:=
      const _ _ _ hG ((actualOldNativeLiftSpinPrice432 _).mono (actualOldNativeBareGammaMassLe432 μ))
    convert (hLap μ).add (hSp.mul (hDiff μ)) using 1 <;> ring
  have hSum:=ActualOldNativeFiniteOpLineJetBound432.sum
    (fun μ t=>(1-(1/2:ℂ)•(S μ t+star (S μ t)))+liftSpin (gammaSpin μ)*((1/2:ℂ)•(S μ t-star (S μ t))))
    Finset.univ 0 (4+3*G) (K+G*K) (K+G*K)
    (by positivity) (by positivity) (by positivity) (fun μ _=>hTerm μ)
  have hTot:ActualOldNativeFiniteOpLineJetBound432
      (fun t=>-1+∑μ:Fin 4,((1-(1/2:ℂ)•(S μ t+star (S μ t)))+liftSpin (gammaSpin μ)*((1/2:ℂ)•(S μ t-star (S μ t)))))
      0 (1+4*(4+3*G)) (4*(K+G*K)) (4*(K+G*K)):=by
    simpa [neg_one_smul] using (hOne.scale (-1)).add hSum
  have hGrad:ActualOldNativeFiniteOpLineJetBound432 (fun _=>liftSpin (n:=n) gradingSpin) 0
    (actualOldNativeSpinFiniteMass432 gradingSpin) 0 0:=
      const _ _ _ (actualOldNativeSpinFiniteMassNonneg432 _) (actualOldNativeLiftSpinPrice432 _)
  unfold actualOldNativeBareCutH432 chir actualOldNativeBareHMass432
  convert hGrad.mul hTot using 1 <;> ring

theorem actualOldNativeBareTLineFullJet432(R B C:ℝ)
    (hB:0<B)(hC:0<C)
    (hFrame:∀(v u:Fin 3→ℝ)(s:Bool),‖v‖≤R→‖u‖≤1→
      ‖deriv (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤B ∧
      ‖iteratedDeriv 2 (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤C)
    (v u:E)(hv:‖v‖≤R)(hu:‖u‖≤1)(cut:NativeSite n):
    let K:=3*(4*(B+C+B^2))
    let D:=actualOldNativeSpinFiniteMass432 gradingSpin*(4*(K+actualOldNativeBareGammaMass432*K))
    let M:=actualOldNativeBareHMass432
    ActualOldNativeFiniteOpLineJetBound432 (fun t=>actualOldNativeBareCutSlack432 cut (Uexp (v+t • u))) 0
      actualOldNativeBareTMass432 (2*M*D/256) ((2*M*D+2*D^2)/256):=by
  have hH:=actualOldNativeBareHLineFullJet432 R B C hB hC hFrame v u hv hu cut
  have hOne:ActualOldNativeFiniteOpLineJetBound432 (fun _=>1:ℝ→Op n) 0 1 0 0:=
    const _ _ _ (by norm_num) ActualOldNativeFiniteOpPrice432.one
  have h:=hOne.add ((hH.mul hH).scale (-(1/256:ℂ)))
  dsimp only at h ⊢
  unfold actualOldNativeBareCutSlack432 slack actualOldNativeBareTMass432
  convert h using 1
  · funext t;rw [sub_eq_add_neg,←neg_smul,pow_two]
  all_goals norm_num <;> ring
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBareHLineFullJet432
#print axioms Step17Source.Occupied.Marked.actualOldNativeBareTLineFullJet432
