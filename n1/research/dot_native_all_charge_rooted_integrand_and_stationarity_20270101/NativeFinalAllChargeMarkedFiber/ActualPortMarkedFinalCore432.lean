import ActualPortMarkedAuxCore432
import ActualPortMarkedHoistCore432
import ActualPortMarkedShiftWords432

/-! Exact body from ActualPortMarkedLiteralCollapse432.lean; imports merged/rebound only. -/
/-! Charge-selected full finite source expansion. Every removed term
has zero literal Berezin value: over-rank lambda powers vanish as
exterior elements, and all other forbidden terms vanish by the three
subset occupations. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
noncomputable section
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]
local instance : DecidableEq (n⊕n) := (inferInstance : LinearOrder (n⊕n)).toDecidableEq
set_option maxHeartbeats 800000

def actualPortMarkedFactor432 (α β k j:ℕ):ℂ := (α.factorial:ℂ)⁻¹*(β.factorial:ℂ)⁻¹*(k.factorial:ℂ)⁻¹*(j.factorial:ℂ)⁻¹

def actualPortMarkedLiteralSummand432 (s:Finset n)(C P:Op n)(α β k j:ℕ)(t:List (n⊕n)):ℂ:=
  actualPortMarkedFactor432 α β k j * actualPortBerezinLight432 (actualPortMarkedQuadTerm432 s C P α β k j t)

theorem actualPortMarkedLiteralSummandZero432 (s:Finset n)(C P:Op n)
    (hC:Commute (cutM s) C)(hCc:Commute (cutM sᶜ) C)(hP:IsStarProjection P)(hCr:cc C=C)(hPC:P*C=C*cc P)
    (l:List n)(t:List (n⊕n))(ht:t∈actualPortShiftExpand432 s l)(α β k j r:ℕ)
    (hr:P.trace=(r:ℂ))
    (hcharge:(l.filter fun i=>i∉s).length+r=(l.filter fun i=>i∈s).length+sᶜ.card)
    (hbad:(t.filter (actualPortRetainedUpper432 s)).length≠0∨β≠0∨2*α≠sᶜ.card∨2*j≠r):
    actualPortMarkedLiteralSummand432 s C P α β k j t=0:=by
  by_cases hcap:2*j≤r
  · have hz:actualPortBerezinLight432 (actualPortMarkedQuadTerm432 s C P α β k j t)=0:=by
      by_contra hn
      obtain ⟨hm,hβ,hj,hα,_⟩:=actualPortMarkedLiteralTermSelection432 s C P hC hCc l t ht α β k j r hcharge hcap hn
      exact hbad.elim (fun h=>h hm) (fun h=>h.elim (fun h=>h hβ) (fun h=>h.elim (fun h=>h hα) (fun h=>h hj)))
    simp [actualPortMarkedLiteralSummand432,hz]
  · have hz:=actualPortMarkedLambdaEmbeddedPowerZero432 P C hP hCr hPC r hr j (by omega)
    unfold actualPortMarkedLiteralSummand432 actualPortMarkedQuadTerm432
    change actualPortMarkedFactor432 α β k j*actualPortBerezinLight432 (_*actualPortGrassForm432 (fromBlocks 0 0 0 (C*P):Op (n⊕n))^j*actualPortGrassWord432 t)=0
    simp [hz]

theorem actualPortMarkedLiteralFiniteCollapse432 (s:Finset n)(C P:Op n)
    (hC:Commute (cutM s) C)(hCc:Commute (cutM sᶜ) C)(hP:IsStarProjection P)(hCr:cc C=C)(hPC:P*C=C*cc P)
    (l:List n)(r c:ℕ)(hr:P.trace=(r:ℂ))(hc:0<c)
    (hcharge:(l.filter fun i=>i∉s).length+r=(l.filter fun i=>i∈s).length+sᶜ.card):
    ∑α∈range c,∑β∈range c,∑k∈range c,∑j∈range c,
      ((actualPortShiftExpand432 s l).map (actualPortMarkedLiteralSummand432 s C P α β k j)).sum=
    ∑α∈range c with 2*α=sᶜ.card,∑k∈range c,∑j∈range c with 2*j=r,
      actualPortMarkedLiteralSummand432 s C P α 0 k j (actualPortShiftMain432 s l):=by
  have hzero:∀α β k j, ((actualPortShiftExpand432 s l).map (actualPortMarkedLiteralSummand432 s C P α β k j)).sum=
      actualPortMarkedLiteralSummand432 s C P α β k j (actualPortShiftMain432 s l):=by
    intro α β k j
    apply actualPortMarkedSourceSumCollapse432 s l
    intro t ht hn
    exact actualPortMarkedLiteralSummandZero432 s C P hC hCc hP hCr hPC l t ht α β k j r hr hcharge (Or.inl hn)
  simp_rw [hzero]
  apply actualPortMarkedFourSumCollapse432 c sᶜ.card r _ _ hc
  intro α β k j hα hβ hk hj hbad
  have hm:actualPortShiftMain432 s l∈actualPortShiftExpand432 s l:=by
    have h:=actualPortShiftUniqueMain432 s l
    have hm:actualPortShiftMain432 s l∈ (actualPortShiftExpand432 s l).filter (fun t=>(t.filter (actualPortRetainedUpper432 s)).isEmpty):=by rw [h];simp
    exact List.mem_of_mem_filter hm
  exact actualPortMarkedLiteralSummandZero432 s C P hC hCc hP hCr hPC l _ hm α β k j r hr hcharge (Or.inr hbad)
end
end Paper
#print axioms Paper.actualPortMarkedLiteralSummandZero432
#print axioms Paper.actualPortMarkedLiteralFiniteCollapse432
set_option autoImplicit true


/-! Exact body from ActualPortMarkedChargeBound432.lean; imports merged/rebound only. -/
/-! One-sided charge bound uses only actual upper-shear degree support,
not a premises about charge or a rotation theorem. Complementing both
chiral blocks later gives the other inequality. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
noncomputable section
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]
local instance : DecidableEq (n⊕n) := (inferInstance : LinearOrder (n⊕n)).toDecidableEq
set_option maxHeartbeats 700000

theorem actualPortMarkedChargeBoundTerm432{m:Type*}[Fintype m][LinearOrder m]
    (S Q Λ:Finset m)(u v r a b m0 α β k d:ℕ)(z:actualPortGrass432 m)
    (hS:S.card=u)(hQ:Q.card=v)(hΛ:Λ.card=u+v)
    (hm:m0≤a)(hd:d≤r)
    (hupper:actualPortSubsetDegree432 S (2*α+m0) z)
    (hlower:actualPortSubsetDegree432 Q (2*β+b+k) z)
    (hlambda:actualPortSubsetDegree432 Λ (d+(a-m0)+k) z)
    (hn:actualPortBerezinLight432 z≠0):b+u≤a+r:=by
  have hu:2*α+m0=u:=by
    by_contra h
    exact hn (actualPortSubsetDegreeBerezinZero432 S _ z hupper (by simpa [hS] using h))
  have hv:2*β+b+k=v:=by
    by_contra h
    exact hn (actualPortSubsetDegreeBerezinZero432 Q _ z hlower (by simpa [hQ] using h))
  have hw:d+(a-m0)+k=u+v:=by
    by_contra h
    exact hn (actualPortSubsetDegreeBerezinZero432 Λ _ z hlambda (by simpa [hΛ] using h))
  omega

theorem actualPortMarkedLiteralTermUnderChargeZero432(s:Finset n)(C P:Op n)
    (hC:Commute (cutM s) C)(hCc:Commute (cutM sᶜ) C)(hP:IsStarProjection P)(hCr:cc C=C)(hPC:P*C=C*cc P)
    (l:List n)(t:List (n⊕n))(ht:t∈actualPortShiftExpand432 s l)(α β k j r:ℕ)
    (hr:P.trace=(r:ℂ))
    (hcharge:(l.filter fun i=>i∉s).length+r<(l.filter fun i=>i∈s).length+sᶜ.card):
    actualPortBerezinLight432 (actualPortMarkedQuadTerm432 s C P α β k j t)=0:=by
  by_cases hj:2*j≤r
  · by_contra hn
    obtain ⟨hu,hv,hw⟩:=actualPortMarkedQuadDegrees432 s C P hC hCc l t ht α β k j
    obtain ⟨hm,_,_⟩:=actualPortShiftCount432 s l t ht
    have h:=actualPortMarkedChargeBoundTerm432 _ _ _ sᶜ.card s.card r _ _ _ α β k (2*j) _
      (by simp [actualPortMarkedUpperSigma432]) (by simp [actualPortMarkedLowerSigma432])
      (by simp [actualPortMarkedLambda432]) hm hj hu hv hw hn
    omega
  · have hzero:=actualPortMarkedLambdaEmbeddedPowerZero432 P C hP hCr hPC r hr j (by omega)
    unfold actualPortMarkedQuadTerm432
    change actualPortBerezinLight432 (_*actualPortGrassForm432 (fromBlocks 0 0 0 (C*P):Op (n⊕n))^j*actualPortGrassWord432 t)=0
    simp [hzero]
end
end Paper
#print axioms Paper.actualPortMarkedChargeBoundTerm432
#print axioms Paper.actualPortMarkedLiteralTermUnderChargeZero432
set_option autoImplicit true


/-! Exact body from ActualPortMarkedReducedRead432.lean; imports merged/rebound only. -/
/-! The retained finite exterior polynomial has exactly the original
native Fock marked read multiplied by one fixed orientation/spectator
scalar. All products and hoists are literal finite operators. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
noncomputable section
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]
local instance : DecidableEq (n⊕n) := (inferInstance : LinearOrder (n⊕n)).toDecidableEq
set_option maxHeartbeats 900000

theorem actualPortMarkedHomCommute432 {m:Type*}[Fintype m][LinearOrder m]
    (C:Op m)(I:Finset ℕ)(x:actualPortGrass432 m):
    Commute (∑j∈I,(j.factorial:ℂ)⁻¹•actualPortGrassForm432 C^j) x:=by
  apply Commute.sum_left
  intro j hj
  exact ((actualPortGrassFormCommute432 C x).pow_left j).smul_left _

theorem actualPortMarkedMainCreation432(s:Finset n)(l:List n):
    actualPortCreationAlg432 (actualPortGrassWord432 (actualPortShiftMain432 s l))=actualPortMarkedRawWord432 s l:=by
  induction l with
  | nil =>
    simp [actualPortGrassWord432,actualPortShiftMain432,actualPortMarkedRawWord432]
    ext i j
    by_cases h:i=j <;> simp [Matrix.one_apply,h]
  | cons i l ih =>
    change actualPortCreationAlg432 (actualPortGrassGen432 (if i∈s then Sum.inl i else Sum.inr i)*
      actualPortGrassWord432 (actualPortShiftMain432 s l))=actualPortMarkedRawOp432 s i*actualPortMarkedRawWord432 s l
    rw [map_mul,actualPortCreationGen432,ih]
    by_cases hi:i∈s <;> simp [hi,actualPortMarkedRawOp432]

theorem actualPortMarkedReducedRead432(s:Finset n)(C P:Op n)(l:List n)(r:ℕ)
    (hC:Commute (cutM sᶜ) C)(hP:IsStarProjection P)(hCr:cc C=C)(hPC:P*C=C*cc P)
    (hr:P.trace=(r:ℂ))(hcap:r≤Fintype.card n)
    (hJ:(C*cutM s)ᵀ= -(C*cutM s))(hSq:(C*cutM s)*(C*cutM s)= -cutM s)
    (hLeft:∀i j,i∉s→(C*cutM s) i j=0)(hRight:∀i j,j∉s→(C*cutM s) i j=0):
    let J:=C*cutM s
    let K:=actualPortCarFourierKernel432 J
    let H:=actualPortLightHoist432 (actualPortLambdaEmb432 (n:=n)) (actualPortUpperSigma432 s)
    let U:=actualPortMarkedUpperHom432 s C
    let L:=actualPortMarkedLambdaHom432 C P r
    let G:=actualPortGrassGaussian432 K
    let W:=actualPortGrassWord432 (actualPortShiftMain432 s l)
    let c:=(actualPortMarkedUpperWave432 s C).ofLp (actualPortUpperSigma432 s)
    actualPortOrientationLight432 (n:=n⊕n)*actualPortBerezinLight432 (U*G*L*W)=
      c*actualPortPairPolyTop432 K (H (basisKet sᶜ))*(acts (actualPortNativeFourierWord432 s J l) (filled (cc P) C)).ofLp sᶜ:=by
  intro J K H U L G W c
  have hU:∀x:actualPortGrass432 (n⊕n),Commute U x:=fun x=>actualPortMarkedHomCommute432 _ _ x
  have hL:∀x:actualPortGrass432 (n⊕n),Commute L x:=fun x=>actualPortMarkedHomCommute432 _ _ x
  have horder:U*G*L*W=G*W*L*U:=by
    calc
      _=G*U*L*W:=by rw [(hU G).eq]
      _=G*L*U*W:=by rw [mul_assoc G U L,(hU L).eq,←mul_assoc]
      _=G*L*W*U:=by rw [mul_assoc (G*L) U W,(hU W).eq,←mul_assoc]
      _=_:=by rw [mul_assoc G L W,(hL W).eq,←mul_assoc]
  rw [horder]
  have ht:=congrArg (fun f:actualPortGrass432 (n⊕n)→ₗ[ℂ]ℂ=>f (G*W*L*U)) actualPortTopFunctionalBerezin432
  change (actualPortCreationVac432 (G*W*L*U)).ofLp univ=actualPortOrientationLight432 (n:=n⊕n)*actualPortBerezinLight432 (G*W*L*U) at ht
  rw [←ht]
  unfold actualPortCreationVac432
  change (acts (actualPortCreationAlg432 (G*W*L*U)) (vacuum (n⊕n))).ofLp univ=_
  rw [map_mul,map_mul,map_mul,act_mul,act_mul,act_mul]
  have hu:acts (actualPortCreationAlg432 U) (vacuum (n⊕n))=c•basisKet (actualPortUpperSigma432 s):=actualPortMarkedUpperHomSpectator432 s C hC
  rw [hu,map_smul,show acts (actualPortCreationAlg432 L) (basisKet (actualPortUpperSigma432 s))=H (filled (cc P) C) from actualPortMarkedLambdaRankHoist432 P C hP hCr hPC r hr hcap _]
  rw [show actualPortCreationAlg432 W=actualPortMarkedRawWord432 s l from actualPortMarkedMainCreation432 s l,map_smul,map_smul,
    WithLp.ofLp_smul,Pi.smul_apply,smul_eq_mul]
  rw [show actualPortCreationAlg432 G=actualPortPairPolyOperator432 K from actualPortCreationGaussianOperator432 K]
  change c*actualPortPairPolyTop432 K (acts (actualPortMarkedRawWord432 s l) (H (filled (cc P) C)))=_
  calc
    _=c*((acts (actualPortNativeFourierWord432 s J l) (filled (cc P) C)).ofLp sᶜ*actualPortPairPolyTop432 K (H (basisKet sᶜ))):=
      congrArg (fun z:ℂ=>c*z) (actualPortMarkedHoistTransfer432 s J hJ hSq hLeft hRight l (filled (cc P) C))
    _=_:=by ring
end
end Paper
#print axioms Paper.actualPortMarkedReducedRead432
set_option autoImplicit true


/-! Exact body from ActualPortMarkedExpandFinite432.lean; imports merged/rebound only. -/
/-! Reassemble the exact original finite polynomial. The full shifted
four-factor Gaussian and ordered source expansion integrate as the
literal finite sum; collapsing it returns the actual upper, mixed,
and occupied lambda polynomials, with factorial coefficients retained. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
noncomputable section
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]
local instance : DecidableEq (n⊕n) := (inferInstance : LinearOrder (n⊕n)).toDecidableEq
set_option maxHeartbeats 900000

theorem actualPortMarkedBerezinList432 {m:Type*}[Fintype m][LinearOrder m]
    (A:actualPortGrass432 m)(L:List (actualPortGrass432 m)):
    actualPortBerezinLight432 (A*L.sum)=(L.map (fun x=>actualPortBerezinLight432 (A*x))).sum:=by
  induction L with
  | nil => simp
  | cons x L ih => simp [mul_add,map_add,ih]

theorem actualPortMarkedThreeSumReverse432 {R:Type*}[AddCommMonoid R](I J K:Finset ℕ)(f:ℕ→ℕ→ℕ→R):
    (∑β∈I,∑k∈J,∑j∈K,f β k j)=∑j∈K,∑k∈J,∑β∈I,f β k j:=by
  calc
    _=∑β∈I,∑j∈K,∑k∈J,f β k j:=by
      apply sum_congr rfl
      intro β hβ
      exact sum_comm
    _=∑j∈K,∑β∈I,∑k∈J,f β k j:=sum_comm
    _=_:=by
      apply sum_congr rfl
      intro j hj
      exact sum_comm

theorem actualPortMarkedFourGaussExpand432(s:Finset n)(C P:Op n)(l:List n):
    let A:=actualPortMarkedBlocks432 s C P 0
    let B:=actualPortMarkedBlocks432 s C P 1
    let K:=actualPortMarkedBlocks432 s C P 2
    let L:=actualPortMarkedBlocks432 s C P 3
    let W:=((actualPortShiftExpand432 s l).map actualPortGrassWord432).sum
    let c:=Fintype.card (n⊕n)+1
    actualPortBerezinLight432 (actualPortGrassGaussian432 A*actualPortGrassGaussian432 B*
      actualPortGrassGaussian432 K*actualPortGrassGaussian432 L*W)=
      ∑α∈range c,∑β∈range c,∑k∈range c,∑j∈range c,
        ((actualPortShiftExpand432 s l).map (actualPortMarkedLiteralSummand432 s C P α β k j)).sum:=by
  intro A B K L W c
  unfold actualPortGrassGaussian432
  rw [Finset.sum_mul,Finset.sum_mul,Finset.sum_mul,Finset.sum_mul,map_sum]
  apply sum_congr rfl;intro α hα
  rw [actualPortMarkedThreeSumReverse432]
  rw [Finset.mul_sum,Finset.sum_mul,map_sum]
  apply sum_congr rfl;intro j hj
  rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_mul,map_sum]
  apply sum_congr rfl;intro k hk
  rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_mul,Finset.sum_mul,map_sum]
  apply sum_congr rfl;intro β hβ
  unfold W
  rw [actualPortMarkedBerezinList432,List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  unfold Function.comp actualPortMarkedLiteralSummand432 actualPortMarkedFactor432 actualPortMarkedQuadTerm432
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul,map_smul,smul_eq_mul,A,B,K,L]
  ring

theorem actualPortMarkedReducedGaussExpand432(s:Finset n)(C P:Op n)(l:List n)(r:ℕ):
    let K:=actualPortMarkedBlocks432 s C P 2
    let c:=Fintype.card (n⊕n)+1
    actualPortBerezinLight432 (actualPortMarkedUpperHom432 s C*actualPortGrassGaussian432 K*
      actualPortMarkedLambdaHom432 C P r*actualPortGrassWord432 (actualPortShiftMain432 s l))=
      ∑α∈range c with 2*α=sᶜ.card,∑k∈range c,∑j∈range c with 2*j=r,
        actualPortMarkedLiteralSummand432 s C P α 0 k j (actualPortShiftMain432 s l):=by
  intro K c
  unfold actualPortMarkedUpperHom432 actualPortGrassGaussian432 actualPortMarkedLambdaHom432
  have hα:(range (Fintype.card (n⊕n)+1)).filter (fun α:ℕ=>α*2=sᶜ.card)=
      (range (Fintype.card (n⊕n)+1)).filter (fun α:ℕ=>2*α=sᶜ.card):=by ext α;simp [Nat.mul_comm]
  have hj:(range (Fintype.card (n⊕n)+1)).filter (fun j:ℕ=>j*2=r)=
      (range (Fintype.card (n⊕n)+1)).filter (fun j:ℕ=>2*j=r):=by ext j;simp [Nat.mul_comm]
  rw [hα,hj]
  rw [Finset.sum_mul,Finset.sum_mul,Finset.sum_mul,map_sum]
  apply sum_congr rfl;intro α hα
  have hcomm:(∑k∈range c,∑j∈range c with 2*j=r,actualPortMarkedLiteralSummand432 s C P α 0 k j (actualPortShiftMain432 s l))=
      ∑j∈range c with 2*j=r,∑k∈range c,actualPortMarkedLiteralSummand432 s C P α 0 k j (actualPortShiftMain432 s l):=sum_comm
  rw [hcomm,Finset.mul_sum,Finset.sum_mul,map_sum]
  apply sum_congr rfl;intro j hj
  rw [Finset.mul_sum,Finset.sum_mul,Finset.sum_mul,map_sum]
  apply sum_congr rfl;intro k hk
  unfold actualPortMarkedLiteralSummand432 actualPortMarkedFactor432 actualPortMarkedQuadTerm432
  simp only [pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,inv_one,smul_mul_assoc,mul_smul_comm,smul_smul,map_smul,smul_eq_mul,K,actualPortMarkedBlocks432]
  ring

theorem actualPortMarkedFullToReduced432(s:Finset n)(C P:Op n)(l:List n)(r:ℕ)
    (hC:Commute (cutM s) C)(hCc:Commute (cutM sᶜ) C)(hP:IsStarProjection P)(hCr:cc C=C)(hPC:P*C=C*cc P)
    (hr:P.trace=(r:ℂ))
    (hcharge:(l.filter fun i=>i∉s).length+r=(l.filter fun i=>i∈s).length+sᶜ.card):
    let A:=actualPortMarkedBlocks432 s C P 0
    let B:=actualPortMarkedBlocks432 s C P 1
    let K:=actualPortMarkedBlocks432 s C P 2
    let L:=actualPortMarkedBlocks432 s C P 3
    let W:=((actualPortShiftExpand432 s l).map actualPortGrassWord432).sum
    actualPortBerezinLight432 (actualPortGrassGaussian432 A*actualPortGrassGaussian432 B*
      actualPortGrassGaussian432 K*actualPortGrassGaussian432 L*W)=
    actualPortBerezinLight432 (actualPortMarkedUpperHom432 s C*actualPortGrassGaussian432 K*
      actualPortMarkedLambdaHom432 C P r*actualPortGrassWord432 (actualPortShiftMain432 s l)):=by
  intro A B K L W
  rw [actualPortMarkedFourGaussExpand432 s C P l,actualPortMarkedReducedGaussExpand432 s C P l r]
  exact actualPortMarkedLiteralFiniteCollapse432 s C P hC hCc hP hCr hPC l r _ hr (Nat.succ_pos _) hcharge
end
end Paper
#print axioms Paper.actualPortMarkedFourGaussExpand432
#print axioms Paper.actualPortMarkedReducedGaussExpand432
#print axioms Paper.actualPortMarkedFullToReduced432
set_option autoImplicit true


/-! Exact body from ActualPortMarkedNativeFiber432.lean; imports merged/rebound only. -/
/-! Same actual native-cut auxiliary polynomial versus original finite
Fock source word. The constant is fixed by a literal reference only;
there is no gauge-dependent phase, Pfaffian inverse or nonzero raw
amplitude premise. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
noncomputable section
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]
local instance : DecidableEq (n⊕n) := (inferInstance : LinearOrder (n⊕n)).toDecidableEq
set_option maxHeartbeats 900000

def actualPortMarkedNativeFiber432(s:Finset n)(C P:Op n)(l:List n):ℂ:=
  let B:=cutM sᶜ
  let G:=B-(1-B)
  let D:=B*P+(1-B)*(1-P)
  actualPortBerezinLight432 (actualPortGrassGaussian432 (actualPortMarkedNativeKernel432 C G D)*
    actualPortGrassWord432 (l.map (Sum.inl:n→n⊕n)))

def actualPortMarkedReferenceScalar432(s:Finset n)(C:Op n):ℂ:=
  let J:=C*cutM s
  let H:=actualPortLightHoist432 (actualPortLambdaEmb432 (n:=n)) (actualPortUpperSigma432 s)
  (actualPortMarkedUpperWave432 s C).ofLp (actualPortUpperSigma432 s)*
    actualPortPairPolyTop432 (actualPortCarFourierKernel432 J) (H (basisKet sᶜ))

theorem actualPortMarkedNativeFiberRead432(s:Finset n)(C P:Op n)(l:List n)(r:ℕ)
    (hC:Cᵀ= -C)(hCr:cc C=C)(hU:C*star C=1)(hB:Commute (cutM sᶜ) C)
    (hP:IsStarProjection P)(hPC:P*C=C*cc P)(hr:P.trace=(r:ℂ))(hcap:r≤Fintype.card n)
    (hcharge:(l.filter fun i=>i∉s).length+r=(l.filter fun i=>i∈s).length+sᶜ.card):
    actualPortOrientationLight432 (n:=n⊕n)*actualPortMarkedNativeFiber432 s C P l=
      actualPortMarkedReferenceScalar432 s C *
        (acts (actualPortNativeFourierWord432 s (C*cutM s) l) (filled (cc P) C)).ofLp sᶜ:=by
  have hB0:Commute (cutM s) C:=actualPortMarkedComplementCommute432 s C hB
  obtain ⟨hJ,hSq,hLeft,hRight⟩:=actualPortMarkedChargeFourierData432 s C hC hCr hU hB0
  unfold actualPortMarkedNativeFiber432
  rw [←actualPortMarkedShearTop432 s,map_mul,
    actualPortMarkedUpperShearGaussian432 (cutM sᶜ) P C (cutM_idp sᶜ).1 (self_t sᶜ) hB,
    actualPortMarkedShearWord432 s l,actualPortCCutComplement432,compl_compl]
  calc
    _=actualPortOrientationLight432 (n:=n⊕n)*actualPortBerezinLight432 (actualPortMarkedUpperHom432 s C*actualPortGrassGaussian432 (actualPortMarkedBlocks432 s C P 2)*actualPortMarkedLambdaHom432 C P r*actualPortGrassWord432 (actualPortShiftMain432 s l)):=
      congrArg (fun z:ℂ=>actualPortOrientationLight432 (n:=n⊕n)*z) (actualPortMarkedFullToReduced432 s C P l r hB0 hB hP hCr hPC hr hcharge)
    _=_:=actualPortMarkedReducedRead432 s C P l r hB hP hCr hPC hr hcap hJ hSq hLeft hRight

theorem actualPortMarkedNativeFiberReferenceCross432(s:Finset n)(C P:Op n)(l:List n)(r:ℕ)
    (hC:Cᵀ= -C)(hCr:cc C=C)(hU:C*star C=1)(hB:Commute (cutM sᶜ) C)
    (hP:IsStarProjection P)(hPC:P*C=C*cc P)(hr:P.trace=(r:ℂ))(hcap:r≤Fintype.card n)
    (hcharge:(l.filter fun i=>i∉s).length+r=(l.filter fun i=>i∈s).length+sᶜ.card):
    actualPortMarkedNativeFiber432 s C P l * pf C sᶜ=
      actualPortMarkedNativeFiber432 s C (cutM sᶜ) [] *
        (acts (actualPortNativeFourierWord432 s (C*cutM s) l) (filled (cc P) C)).ofLp sᶜ:=by
  have h:=actualPortMarkedNativeFiberRead432 s C P l r hC hCr hU hB hP hPC hr hcap hcharge
  have href:=actualPortMarkedNativeFiberRead432 s C (cutM sᶜ) [] sᶜ.card hC hCr hU hB (cutM_idp sᶜ)
      (by rw [cut_real];exact hB.eq) (trace_cut sᶜ) (card_le_univ _) (by simp)
  simp only [cut_real,actualPortNativeFourierWord432,List.map_nil,List.prod_nil,act_one] at href
  have hb:(filled (cutM sᶜ) C).ofLp sᶜ=pf C sᶜ:=by unfold filled;rw [cutLine,cut_oneAct];simp [pf]
  rw [hb] at href
  have ho:actualPortOrientationLight432 (n:=n⊕n)≠0:=by
    intro hz;have h1:=actualPortOrientationSign432 (n:=n⊕n);rw [hz,zero_mul] at h1;exact zero_ne_one h1
  apply mul_left_cancel₀ ho
  rw [←mul_assoc,h,←mul_assoc,href]
  ring
end
end Paper
#print axioms Paper.actualPortMarkedNativeFiberRead432
#print axioms Paper.actualPortMarkedNativeFiberReferenceCross432
set_option autoImplicit true


/-! Exact body from ActualPortMarkedRawBeam432.lean; imports merged/rebound only. -/
/-! Exact native physical marked sea beam. The post-shear conjugate
filled wave yields the conjugate of the actual sea read, with one
constant reference Pfaffian; no U-dependent phase is used. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
open scoped InnerProductSpace
noncomputable section
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]
local instance : DecidableEq (n⊕n) := (inferInstance : LinearOrder (n⊕n)).toDecidableEq
set_option maxHeartbeats 800000

theorem actualPortCCPut432(i:n):cc (put i)=put i:=by
  ext t u
  rw [cc_apply]
  simp only [put_entry]
  split_ifs <;> simp

theorem actualPortCCTake432(i:n):cc (takeF i)=takeF i:=by
  change cc (star (put i))=star (put i)
  rw [cc_star,actualPortCCPut432]

theorem actualPortCCSum432 {ι:Type*}[Fintype ι](f:ι→FC n):cc (∑i,f i)=∑i,cc (f i):=by
  ext t u
  simp only [cc_apply,Matrix.sum_apply,star_sum]

theorem actualPortCCNativeFourierOp432(s:Finset n)(J:Op n)(hJ:cc J=J)(i:n):
    cc (actualPortNativeFourierOp432 s J i)=actualPortNativeFourierOp432 s J i:=by
  unfold actualPortNativeFourierOp432
  split_ifs
  · rw [cc_neg,actualPortCCSum432]
    congr 1
    apply sum_congr rfl
    intro j hj
    rw [cc_smul,actualPortCCTake432]
    congr 1
    exact congrArg (fun A:Op n=>A i j) hJ
  · exact actualPortCCPut432 i

theorem actualPortCCNativeFourierWord432(s:Finset n)(J:Op n)(hJ:cc J=J)(l:List n):
    cc (actualPortNativeFourierWord432 s J l)=actualPortNativeFourierWord432 s J l:=by
  induction l with
  | nil => simp [actualPortNativeFourierWord432]
  | cons i l ih =>
    change cc (actualPortNativeFourierOp432 s J i*actualPortNativeFourierWord432 s J l)=_
    rw [cc_mul,actualPortCCNativeFourierOp432 s J hJ,ih]
    rfl

theorem actualPortMarkedNativeRawBeam432(s:Finset n)(C P:Op n)(l:List n)(r:ℕ)
    (hC:Cᵀ= -C)(hCr:cc C=C)(hU:C*star C=1)(hB:Commute (cutM sᶜ) C)
    (hP:IsStarProjection P)(hPC:P*C=C*cc P)(hr:P.trace=(r:ℂ))(hcap:r≤Fintype.card n)
    (href:‖pf C sᶜ‖=1)
    (hcharge:(l.filter fun i=>i∉s).length+r=(l.filter fun i=>i∈s).length+sᶜ.card):
    actualPortMarkedNativeFiber432 s C P l=
      actualPortMarkedNativeFiber432 s C (cutM sᶜ) [] *
      star (inner ℂ (filled (cutM sᶜ) C) (acts (actualPortNativeFourierWord432 s (C*cutM s) l) (filled P C))):=by
  let A:=actualPortNativeFourierWord432 s (C*cutM s) l
  have hA:cc A=A:=actualPortCCNativeFourierWord432 s (C*cutM s) (by rw [cc_mul,hCr,cut_real]) l
  have hc:acts A (filled (cc P) C)=actualPortWaveCC432 (acts A (filled P C)):=by
    rw [actualPortWaveCCFilled432 P C hP hC hCr hPC r hr hcap,←actualPortWaveCCActs432,hA]
  have h:=actualPortMarkedNativeFiberReferenceCross432 s C P l r hC hCr hU hB hP hPC hr hcap hcharge
  change actualPortMarkedNativeFiber432 s C P l*pf C sᶜ=actualPortMarkedNativeFiber432 s C (cutM sᶜ) []*(acts A (filled (cc P) C)).ofLp sᶜ at h
  rw [hc] at h
  change actualPortMarkedNativeFiber432 s C P l*pf C sᶜ=actualPortMarkedNativeFiber432 s C (cutM sᶜ) []*star ((acts A (filled P C)).ofLp sᶜ) at h
  have hp:star (pf C sᶜ)=pf C sᶜ:=by rw [←actualPortPfCc432 C hC,hCr]
  have hpp:pf C sᶜ*pf C sᶜ=1:=by have h0:=scale_unit_self href;rw [hp] at h0;exact h0
  have hb:filled (cutM sᶜ) C=pf C sᶜ•basisKet sᶜ:=by unfold filled;rw [cutLine,cut_oneAct];rfl
  rw [hb,inner_smul_left,basis_inner,star_mul']
  change actualPortMarkedNativeFiber432 s C P l=actualPortMarkedNativeFiber432 s C (cutM sᶜ) []*(star (star (pf C sᶜ))*star ((acts A (filled P C)).ofLp sᶜ))
  rw [star_star]
  calc
    _=actualPortMarkedNativeFiber432 s C P l*(pf C sᶜ*pf C sᶜ):=by rw [hpp,mul_one]
    _=_:=by rw [←mul_assoc,h];ring
end
end Paper
#print axioms Paper.actualPortMarkedNativeRawBeam432
set_option autoImplicit true


/-! Exact body from ActualPortMarkedNativeCharge432.lean; imports merged/rebound only. -/
/-! Off-charge is zero in the same native auxiliary polynomial itself.
The upper shear gives a one-sided inequality. Complement both chiral
and occupied projections while reversing C; the literal kernel and
source stay unchanged, and the opposite inequality follows. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
noncomputable section
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]
local instance : DecidableEq (n⊕n) := (inferInstance : LinearOrder (n⊕n)).toDecidableEq
set_option maxHeartbeats 800000

theorem actualPortMarkedNativeFiberUnderChargeZero432(s:Finset n)(C P:Op n)(l:List n)(r:ℕ)
    (hCr:cc C=C)(hB:Commute (cutM sᶜ) C)(hP:IsStarProjection P)(hPC:P*C=C*cc P)(hr:P.trace=(r:ℂ))
    (hcharge:(l.filter fun i=>i∉s).length+r<(l.filter fun i=>i∈s).length+sᶜ.card):
    actualPortMarkedNativeFiber432 s C P l=0:=by
  have hB0:Commute (cutM s) C:=actualPortMarkedComplementCommute432 s C hB
  unfold actualPortMarkedNativeFiber432
  rw [←actualPortMarkedShearTop432 s,map_mul,
    actualPortMarkedUpperShearGaussian432 (cutM sᶜ) P C (cutM_idp sᶜ).1 (self_t sᶜ) hB,
    actualPortMarkedShearWord432 s l,actualPortCCutComplement432,compl_compl]
  calc
    _=∑α∈range (Fintype.card (n⊕n)+1),∑β∈range (Fintype.card (n⊕n)+1),∑k∈range (Fintype.card (n⊕n)+1),∑j∈range (Fintype.card (n⊕n)+1),
      ((actualPortShiftExpand432 s l).map (actualPortMarkedLiteralSummand432 s C P α β k j)).sum:=actualPortMarkedFourGaussExpand432 s C P l
    _=0:=by
      apply sum_eq_zero;intro α hα
      apply sum_eq_zero;intro β hβ
      apply sum_eq_zero;intro k hk
      apply sum_eq_zero;intro j hj
      apply List.sum_eq_zero
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨t,ht,rfl⟩:=hx
      simp [actualPortMarkedLiteralSummand432,actualPortMarkedLiteralTermUnderChargeZero432 s C P hB0 hB hP hCr hPC l t ht α β k j r hr hcharge]

theorem actualPortMarkedComplementProjection432(P:Op n)(hP:IsStarProjection P):IsStarProjection (1-P):=by
  constructor
  · change (1-P)*(1-P)=1-P
    calc _=1-P-P+P*P:=by noncomm_ring
         _=_:=by rw [hP.isIdempotentElem.eq];noncomm_ring
  · change star (1-P)=1-P
    rw [star_sub,star_one,hP.isSelfAdjoint.star_eq]

theorem actualPortMarkedComplementTrace432(P:Op n)(r:ℕ)(hr:P.trace=(r:ℂ))(hcap:r≤Fintype.card n):
    (1-P).trace=(↑(Fintype.card n-r):ℂ):=by
  rw [trace_sub,trace_one,hr,Nat.cast_sub hcap]

theorem actualPortMarkedNativeFiberComplement432(s:Finset n)(C P:Op n)(l:List n):
    actualPortMarkedNativeFiber432 s C P l=actualPortMarkedNativeFiber432 sᶜ (-C) (1-P) l:=by
  unfold actualPortMarkedNativeFiber432
  have hB:cutM s=1-cutM sᶜ:=by rw [actualPortCCutComplement432,compl_compl]
  rw [compl_compl,hB]
  have he:(1-(1-cutM sᶜ))=cutM sᶜ:=by noncomm_ring
  have hG: (-C)*((1-cutM sᶜ)-(1-(1-cutM sᶜ)))=C*(cutM sᶜ-(1-cutM sᶜ)):=by noncomm_ring
  have hD:(1-cutM sᶜ)*(1-P)+(1-(1-cutM sᶜ))*(1-(1-P))=
      cutM sᶜ*P+(1-cutM sᶜ)*(1-P):=by noncomm_ring
  unfold actualPortMarkedNativeKernel432
  dsimp only
  rw [hG,hD]

theorem actualPortMarkedNativeFiberOffChargeZero432(s:Finset n)(C P:Op n)(l:List n)(r:ℕ)
    (hCr:cc C=C)(hB:Commute (cutM sᶜ) C)(hP:IsStarProjection P)(hPC:P*C=C*cc P)
    (hr:P.trace=(r:ℂ))(hcap:r≤Fintype.card n)
    (hcharge:(l.filter fun i=>i∉s).length+r≠(l.filter fun i=>i∈s).length+sᶜ.card):
    actualPortMarkedNativeFiber432 s C P l=0:=by
  by_cases hlt:(l.filter fun i=>i∉s).length+r<(l.filter fun i=>i∈s).length+sᶜ.card
  · exact actualPortMarkedNativeFiberUnderChargeZero432 s C P l r hCr hB hP hPC hr hlt
  · rw [actualPortMarkedNativeFiberComplement432 s C P l]
    apply actualPortMarkedNativeFiberUnderChargeZero432 sᶜ (-C) (1-P) l (Fintype.card n-r)
    · rw [cc_neg,hCr]
    · rw [compl_compl];exact (actualPortMarkedComplementCommute432 s C hB).neg_right
    · exact actualPortMarkedComplementProjection432 P hP
    · rw [cc_sub,cc_one,sub_mul,one_mul,mul_neg,mul_sub,mul_one,neg_mul,hPC]
    · exact actualPortMarkedComplementTrace432 P r hr hcap
    · have hs:s.card+sᶜ.card=Fintype.card n:=by simp
      simp only [mem_compl,not_not,compl_compl] at *
      omega
end
end Paper
#print axioms Paper.actualPortMarkedNativeFiberUnderChargeZero432
#print axioms Paper.actualPortMarkedNativeFiberComplement432
#print axioms Paper.actualPortMarkedNativeFiberOffChargeZero432
set_option autoImplicit true


/-! Exact body from ActualPortMarkedAllChargeBeam432.lean; imports merged/rebound only. -/
/-! The full native source law is all-rank and all-charge. The target
auxiliary fiber and actual native Fock word both vanish for other
charge sectors; the charge-selected identity gives the nontrivial
undivided marked matrix element. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
open scoped InnerProductSpace
noncomputable section
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]
local instance : DecidableEq (n⊕n) := (inferInstance : LinearOrder (n⊕n)).toDecidableEq
set_option maxHeartbeats 700000

theorem actualPortMarkedNativeRawOffChargeBeam432(s:Finset n)(C P:Op n)(l:List n)(r:ℕ)
    (hP:IsStarProjection P)(hr:P.trace=(r:ℂ))(hcap:r≤Fintype.card n)
    (hcharge:(l.filter fun i=>i∉s).length+r≠(l.filter fun i=>i∈s).length+sᶜ.card):
    inner ℂ (filled (cutM sᶜ) C) (acts (actualPortNativeFourierWord432 s (C*cutM s) l) (filled P C))=0:=by
  have h:=actualPortIntGradeFourierWord432 s (C*cutM s) l r (filled P C) (actualPortIntGradeFilled432 P C hP r hr hcap)
  have hb:filled (cutM sᶜ) C=pf C sᶜ•basisKet sᶜ:=by unfold filled;rw [cutLine,cut_oneAct];rfl
  rw [hb,inner_smul_left,basis_inner,h _ (by omega),mul_zero]

theorem actualPortMarkedAllChargeBeam432(s:Finset n)(C P:Op n)(l:List n)(r:ℕ)
    (hC:Cᵀ= -C)(hCr:cc C=C)(hU:C*star C=1)(hB:Commute (cutM sᶜ) C)
    (hP:IsStarProjection P)(hPC:P*C=C*cc P)(hr:P.trace=(r:ℂ))(hcap:r≤Fintype.card n)
    (href:‖pf C sᶜ‖=1):
    actualPortMarkedNativeFiber432 s C P l=
      actualPortMarkedNativeFiber432 s C (cutM sᶜ) [] *
      star (inner ℂ (filled (cutM sᶜ) C) (acts (actualPortNativeFourierWord432 s (C*cutM s) l) (filled P C))):=by
  by_cases hcharge:(l.filter fun i=>i∉s).length+r=(l.filter fun i=>i∈s).length+sᶜ.card
  · exact actualPortMarkedNativeRawBeam432 s C P l r hC hCr hU hB hP hPC hr hcap href hcharge
  · rw [actualPortMarkedNativeFiberOffChargeZero432 s C P l r hCr hB hP hPC hr hcap hcharge,
      actualPortMarkedNativeRawOffChargeBeam432 s C P l r hP hr hcap hcharge,star_zero,mul_zero]
end
end Paper
#print axioms Paper.actualPortMarkedNativeRawOffChargeBeam432
#print axioms Paper.actualPortMarkedAllChargeBeam432
set_option autoImplicit true


/-! Exact body from ActualPortMarkedComplexWords432.lean; imports merged/rebound only. -/
/-! Exact multilinear source extension. The auxiliary σ polynomial is
linear in each complex source vector. The native reader uses the
conjugate coefficient before taking the conjugate sea matrix element;
this is not an assumed source identification or hidden real-basis step. -/
namespace Paper
open YM YM.CF YM.CF.Fock Matrix Finset
open scoped InnerProductSpace
noncomputable section
variable {n:Type*}[Fintype n][LinearOrder n][LinearOrder (n⊕n)]
local instance : DecidableEq (n⊕n) := (inferInstance : LinearOrder (n⊕n)).toDecidableEq
set_option maxHeartbeats 900000

def actualPortSigmaLinear432(v:n→ℂ):actualPortGrass432 (n⊕n):=
  ∑i,v i•actualPortGrassGen432 (Sum.inl i:n⊕n)

def actualPortSigmaLinearWord432(vs:List (n→ℂ)):actualPortGrass432 (n⊕n):=
  (vs.map actualPortSigmaLinear432).prod

def actualPortNativeReaderAnti432(s:Finset n)(J:Op n)(v:n→ℂ):FC n:=
  ∑i,star (v i)•actualPortNativeFourierOp432 s J i

def actualPortNativeReaderAntiWord432(s:Finset n)(J:Op n)(vs:List (n→ℂ)):FC n:=
  (vs.map (actualPortNativeReaderAnti432 s J)).prod

def actualPortMarkedNativeFiberPoly432(s:Finset n)(C P:Op n)(O:actualPortGrass432 (n⊕n)):ℂ:=
  let B:=cutM sᶜ
  let G:=B-(1-B)
  let D:=B*P+(1-B)*(1-P)
  actualPortBerezinLight432 (actualPortGrassGaussian432 (actualPortMarkedNativeKernel432 C G D)*O)

theorem actualPortMarkedNativePrefixPoly432(s:Finset n)(C P:Op n)(l:List n):
    actualPortMarkedNativeFiberPoly432 s C P (actualPortGrassWord432 (l.map (Sum.inl:n→n⊕n)))=
    actualPortMarkedNativeFiber432 s C P l:=rfl

theorem actualPortSigmaPrefixAppend432(l:List n)(i:n):
    actualPortGrassWord432 ((l++[i]).map (Sum.inl:n→n⊕n))=
      actualPortGrassWord432 (l.map (Sum.inl:n→n⊕n))*actualPortGrassGen432 (Sum.inl i:n⊕n):=by
  simp [actualPortGrassWord432,List.map_append,List.prod_append]

theorem actualPortNativePrefixAppend432(s:Finset n)(J:Op n)(l:List n)(i:n):
    actualPortNativeFourierWord432 s J (l++[i])=
      actualPortNativeFourierWord432 s J l*actualPortNativeFourierOp432 s J i:=by
  simp [actualPortNativeFourierWord432,List.map_append,List.prod_append]

theorem actualPortMarkedComplexWords432(s:Finset n)(C P:Op n)(r:ℕ)
    (hC:Cᵀ= -C)(hCr:cc C=C)(hU:C*star C=1)(hB:Commute (cutM sᶜ) C)
    (hP:IsStarProjection P)(hPC:P*C=C*cc P)(hr:P.trace=(r:ℂ))(hcap:r≤Fintype.card n)
    (href:‖pf C sᶜ‖=1)(l:List n)(vs:List (n→ℂ)):
    actualPortMarkedNativeFiberPoly432 s C P (actualPortGrassWord432 (l.map (Sum.inl:n→n⊕n))*actualPortSigmaLinearWord432 vs)=
      actualPortMarkedNativeFiber432 s C (cutM sᶜ) []*
      star (inner ℂ (filled (cutM sᶜ) C) (acts (actualPortNativeFourierWord432 s (C*cutM s) l*
        actualPortNativeReaderAntiWord432 s (C*cutM s) vs) (filled P C))):=by
  induction vs generalizing l with
  | nil =>
    simp only [actualPortSigmaLinearWord432,List.map_nil,List.prod_nil,mul_one,actualPortNativeReaderAntiWord432]
    rw [actualPortMarkedNativePrefixPoly432]
    exact actualPortMarkedAllChargeBeam432 s C P l r hC hCr hU hB hP hPC hr hcap href
  | cons v vs ih =>
    let A:=actualPortGrassWord432 (l.map (Sum.inl:n→n⊕n))
    let M:=actualPortNativeFourierWord432 s (C*cutM s) l
    let W:=actualPortSigmaLinearWord432 vs
    let R:=actualPortNativeReaderAntiWord432 s (C*cutM s) vs
    let F:=actualPortMarkedNativeFiber432 s C (cutM sᶜ) []
    change actualPortMarkedNativeFiberPoly432 s C P (A*(actualPortSigmaLinear432 v*W))=
      F*star (inner ℂ (filled (cutM sᶜ) C) (acts (M*(actualPortNativeReaderAnti432 s (C*cutM s) v*R)) (filled P C)))
    have hleft:actualPortMarkedNativeFiberPoly432 s C P (A*(actualPortSigmaLinear432 v*W))=
      ∑i,v i*actualPortMarkedNativeFiberPoly432 s C P (actualPortGrassWord432 ((l++[i]).map (Sum.inl:n→n⊕n))*W):=by
      unfold actualPortMarkedNativeFiberPoly432 actualPortSigmaLinear432
      dsimp only
      rw [Finset.sum_mul,Finset.mul_sum,Finset.mul_sum,map_sum]
      simp only [mul_smul_comm,smul_mul_assoc,map_smul,smul_eq_mul,actualPortSigmaPrefixAppend432]
      apply sum_congr rfl
      intro i hi
      congr 1
      change actualPortBerezinLight432 (_*(A*(actualPortGrassGen432 (Sum.inl i:n⊕n)*W)))=_
      rw [mul_assoc A]
    have hright:F*star (inner ℂ (filled (cutM sᶜ) C) (acts (M*(actualPortNativeReaderAnti432 s (C*cutM s) v*R)) (filled P C)))=
      ∑i,v i*(F*star (inner ℂ (filled (cutM sᶜ) C) (acts (actualPortNativeFourierWord432 s (C*cutM s) (l++[i])*R) (filled P C)))):=by
      unfold actualPortNativeReaderAnti432
      rw [Finset.sum_mul,Finset.mul_sum,act_sum,inner_sum,star_sum]
      simp only [Matrix.smul_mul,Matrix.mul_smul,act_smul,inner_smul_right,star_mul',star_star,actualPortNativePrefixAppend432]
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro i hi
      rw [←mul_assoc M]
      ring
    rw [hleft,hright]
    apply sum_congr rfl
    intro i hi
    exact congrArg (fun z:ℂ=>v i*z) (ih (l++[i]))
end
end Paper
#print axioms Paper.actualPortMarkedComplexWords432
set_option autoImplicit true
