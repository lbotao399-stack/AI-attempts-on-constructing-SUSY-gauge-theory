import Step05ActualNativePriorMonomialMultivarFour432
import Step05ActualNativeLocalSmoothSeriesFour432
import Step05ActualNativePhysicalEllMultivarSmooth432
import Step05ActualNativeSignedPriorDerivativeRadial432

/-! Actual inherited original weighted bank gives its whole finite
physical C4 germ, not only radial coefficients. Every numbered
relative placement and every color/face stays in the same sum.
The derivative price is polynomial in literal route length and
absorbed by the given original positive exponential bank weight. -/
set_option maxHeartbeats 1000000
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
open XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix BigOperators Matrix.Norms.L2Operator ContDiff
variable {n:ℕ}[NeZero n]
local notation "V" => RawTopPhysicalPotential432 n

theorem rawTopNativeActualWeightedPriorMultivarFour432
    {Q Z:Type}[Fintype Q](s:ℕ)(x:Site n)(route:Z→Fin s→List Step)(f:Q→Fin s→HistTwo)(c:Q→Fin s→Fin 3)
    (P:Z→ℕ)(hLen:∀z i,(route z i).length≤P z)
    (b:Q→Z→ℝ)(u:ℝ)(hu:0<u)
    (hBank:∀q,Summable (fun z=>|b q z| * Real.exp (u*(P z:ℝ)))):
    ContDiffAt ℝ 4 (fun A:V=>∑'t:Q×Z,b t.1 t.2*
      ∏i:Fin s,rawTopNativePhysicalCovLeaf432 x (route t.2 i) (orderedFaceAxis (f t.1 i) 0)
        (orderedFaceAxis (f t.1 i) 1) (c t.1 i) A) 0:=by
  obtain ⟨D,hD,hDesc⟩:=rawTopNativePhysicalDescriptorDerivativeBoundFour432 (n:=n)
  let C:=1+∑a:Fin 3,‖rawTopColorCoeffCLM432 a‖
  let F:=fun (t:Q×Z)(A:V)=>b t.1 t.2*∏i:Fin s,rawTopNativePhysicalCovLeaf432 x (route t.2 i)
    (orderedFaceAxis (f t.1 i) 0) (orderedFaceAxis (f t.1 i) 1) (c t.1 i) A
  let K:=fun k:ℕ=>C^s*(2*((s:ℝ)*D)/u)^k*(k.factorial:ℝ)*Real.exp (2*u)
  let v:=fun k:ℕ=>fun t:Q×Z=>K k*(|b t.1 t.2| * Real.exp (u*(P t.2:ℝ)))
  have hK(k:ℕ):0≤K k:=by unfold K C;positivity
  have hv0:∀k t,0≤v k t:=fun k t=>mul_nonneg (hK k) (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
  have hv:∀k:ℕ,k≤4→Summable (v k):=by
    intro k _
    have hs:Summable (fun t:Q×Z=>|b t.1 t.2| * Real.exp (u*(P t.2:ℝ))):=
      (summable_prod_of_nonneg (fun t=>mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)).mpr
        ⟨hBank,(hasSum_fintype _).summable⟩
    exact hs.mul_left (K k)
  have hmono(t:Q×Z):=rawTopNativeActualPriorMonomialMultivarFour432 D hD hDesc s x (route t.2) (f t.1) (c t.1) (P t.2) (hLen t.2)
  have hF:∀t,ContDiff ℝ 4 (F t):=fun t=>ContDiff.const_smul (b t.1 t.2) (hmono t).1
  have hPrice:∀k:ℕ,k≤4→∀t:Q×Z,∀A:V,A∈Metric.closedBall (0:V) 1→
      ‖iteratedFDeriv ℝ k (F t) A‖≤v k t:=by
    intro k hk t A hA
    unfold F
    rw [show (fun A':V=>b t.1 t.2*∏i:Fin s,rawTopNativePhysicalCovLeaf432 x (route t.2 i)
      (orderedFaceAxis (f t.1 i) 0) (orderedFaceAxis (f t.1 i) 1) (c t.1 i) A')=
      b t.1 t.2 • (fun A':V=>∏i:Fin s,rawTopNativePhysicalCovLeaf432 x (route t.2 i)
      (orderedFaceAxis (f t.1 i) 0) (orderedFaceAxis (f t.1 i) 1) (c t.1 i) A') from rfl]
    rw [iteratedFDeriv_const_smul_apply ((hmono t).1.of_le (by exact_mod_cast hk)).contDiffAt]
    rw [norm_smul,Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left ((hmono t).2 k hk A hA) (abs_nonneg _)).trans ?_
    have hp:=rawTopNativePathPolynomialAbsorb432 u ((s:ℝ)*D) hu (by positivity) k (P t.2)
    have he:(s:ℝ)*(((2*P t.2+4:ℕ):ℝ)*D)=(((2*P t.2+4:ℕ):ℝ)*((s:ℝ)*D)):=by ring
    rw [he]
    unfold v K
    calc
      _≤|b t.1 t.2| *(C^s*((2*((s:ℝ)*D)/u)^k*(k.factorial:ℝ)*Real.exp (2*u)*Real.exp (u*(P t.2:ℝ)))):=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (by positivity)) (abs_nonneg _)
      _=_:=by ring
  exact rawTopNativeLocalSmoothSeriesFour432 F v hF hv hv0 hPrice

variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
theorem rawTopNativeActualC3PriorMultivarFour432(bank:RawTopDirectC3Bank432)(u:ℝ)(hu:0<u)
    (hBank:rawTopActualC3PriorWeighted432 bank u):
    ContDiffAt ℝ 4 (fun A:RawTopPhysicalPotential432 N.val=>rawTopActualC3PriorValue432 N bank A 1) 0:=by
  unfold rawTopActualC3PriorValue432 rawTopWeightedMonomialValue432
  apply ContDiffAt.sum
  intro x _
  change ContDiffAt ℝ 4 (fun A:RawTopPhysicalPotential432 N.val=>
    ∑'t:RawTopActualC3Label432×(Fin 2→LiftVector),bank t.2 t.1.1 t.1.2*
      rawTopActualC3Monomial432 N A x t.2 t.1.1 t.1.2 1) 0
  have hLeaf(A:RawTopPhysicalPotential432 N.val)(z:Fin 2→LiftVector)(f:Fin 3→HistTwo)(c:Fin 3→Fin 3):
      rawTopActualC3Monomial432 N A x z f c 1=
      ∏i:Fin 3,rawTopNativePhysicalCovLeaf432 x (rawTopDirectC3Route432 z i)
        (orderedFaceAxis (f i) 0) (orderedFaceAxis (f i) 1) (c i) A:=by
    unfold rawTopActualC3Monomial432
    apply Finset.prod_congr rfl
    intro i _
    exact rawTopNativePhysicalRealCovLeafRead432 A 1 x _ _ _ _
  simp_rw [hLeaf]
  have hLen(z:Fin 2→LiftVector)(i:Fin 3):(rawTopDirectC3Route432 z i).length≤rawTopActualC3RouteLength432 z:=by
    have hh: (rawTopDirectC3Route432 z i).length≤∑j:Fin 3,(rawTopDirectC3Route432 z j).length:=
      Finset.single_le_sum (f:=fun j:Fin 3=>(rawTopDirectC3Route432 z j).length) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
    simpa [rawTopActualC3RouteLength432,Fin.sum_univ_succ,Nat.add_assoc] using hh
  have hB(q:RawTopActualC3Label432):Summable (fun z=>|bank z q.1 q.2| * Real.exp (u*(rawTopActualC3RouteLength432 z:ℝ))) :=by
    apply Summable.of_nonneg_of_le (fun _=>by positivity) _ (hBank q)
    intro z
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show rawTopActualC3RouteLength432 z≤rawTopActualC3RouteLength432 z+4 by omega)) hu.le
  exact rawTopNativeActualWeightedPriorMultivarFour432 (Q:=RawTopActualC3Label432) 3 x rawTopDirectC3Route432 (fun q=>q.1) (fun q=>q.2)
    rawTopActualC3RouteLength432 hLen (fun q z=>bank z q.1 q.2) u hu hB

theorem rawTopNativeActualC4PriorMultivarFour432(bank:RawTopDirectC4Bank432)(u:ℝ)(hu:0<u)
    (hBank:rawTopActualC4PriorWeighted432 bank u):
    ContDiffAt ℝ 4 (fun A:RawTopPhysicalPotential432 N.val=>rawTopActualC4PriorValue432 N bank A 1) 0:=by
  unfold rawTopActualC4PriorValue432 rawTopWeightedMonomialValue432
  apply ContDiffAt.sum
  intro x _
  change ContDiffAt ℝ 4 (fun A:RawTopPhysicalPotential432 N.val=>
    ∑'t:RawTopActualC4Label432×(Fin 3→LiftVector),bank t.2 t.1.1 t.1.2*
      rawTopActualC4Monomial432 N A x t.2 t.1.1 t.1.2 1) 0
  have hLeaf(A:RawTopPhysicalPotential432 N.val)(z:Fin 3→LiftVector)(f:Fin 4→HistTwo)(c:Fin 4→Fin 3):
      rawTopActualC4Monomial432 N A x z f c 1=
      ∏i:Fin 4,rawTopNativePhysicalCovLeaf432 x (rawTopDirectC4Route432 z i)
        (orderedFaceAxis (f i) 0) (orderedFaceAxis (f i) 1) (c i) A:=by
    unfold rawTopActualC4Monomial432
    apply Finset.prod_congr rfl
    intro i _
    exact rawTopNativePhysicalRealCovLeafRead432 A 1 x _ _ _ _
  simp_rw [hLeaf]
  have hLen(z:Fin 3→LiftVector)(i:Fin 4):(rawTopDirectC4Route432 z i).length≤rawTopActualC4RouteLength432 z:=by
    have hh: (rawTopDirectC4Route432 z i).length≤∑j:Fin 4,(rawTopDirectC4Route432 z j).length:=
      Finset.single_le_sum (f:=fun j:Fin 4=>(rawTopDirectC4Route432 z j).length) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
    simpa [rawTopActualC4RouteLength432,Fin.sum_univ_succ,Nat.add_assoc] using hh
  have hB(q:RawTopActualC4Label432):Summable (fun z=>|bank z q.1 q.2| * Real.exp (u*(rawTopActualC4RouteLength432 z:ℝ))) :=by
    apply Summable.of_nonneg_of_le (fun _=>by positivity) _ (hBank q)
    intro z
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show rawTopActualC4RouteLength432 z≤rawTopActualC4RouteLength432 z+6 by omega)) hu.le
  exact rawTopNativeActualWeightedPriorMultivarFour432 (Q:=RawTopActualC4Label432) 4 x rawTopDirectC4Route432 (fun q=>q.1) (fun q=>q.2)
    rawTopActualC4RouteLength432 hLen (fun q z=>bank z q.1 q.2) u hu hB

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualWeightedPriorMultivarFour432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualC3PriorMultivarFour432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualC4PriorMultivarFour432
