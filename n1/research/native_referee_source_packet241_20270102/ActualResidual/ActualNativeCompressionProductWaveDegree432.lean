import ActualOldNativeFirstPathShapes432
import Mathlib.Analysis.Complex.Exponential
namespace Step17Source.Occupied.Marked
open Matrix
open scoped Matrix BigOperators
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
variable {I J K Read:Type}

/-- Degree of the actual wave scalar on each original, uncollapsed
ordered label. There is no independent coefficient model. -/
def ActualNativeWaveDegree432 {A B:ActualCountableColorPath I J Read}
    (h:ActualOldNativeFixedCountableShape432 A B)(q:ℂ)(d:ℕ):Prop:=
  ∀i j p,∃k:ℕ,k≤d ∧ A.coeff i j p=q^k • B.coeff i j (h.shape i j p)
namespace ActualNativeWaveDegree432

theorem refl(A:ActualCountableColorPath I J Read)(q:ℂ):
    ActualNativeWaveDegree432 (ActualOldNativeFixedCountableShape432.refl A) q 0:=by
  intro i j p
  exact ⟨0,le_rfl,by simp [ActualOldNativeFixedCountableShape432.refl]⟩

theorem mul {A A':ActualCountableColorPath I J Read}{B B':ActualCountableColorPath J K Read}
    {hA:ActualOldNativeFixedCountableShape432 A A'}{hB:ActualOldNativeFixedCountableShape432 B B'}
    {q:ℂ}{d e:ℕ}(ha:ActualNativeWaveDegree432 hA q d)(hb:ActualNativeWaveDegree432 hB q e):
    ActualNativeWaveDegree432 (hA.mul hB) q (d+e):=by
  intro i j p
  obtain ⟨k,hk,ha'⟩:=ha i p.1 p.2.1
  obtain ⟨l,hl,hb'⟩:=hb p.1 j p.2.2
  refine ⟨k+l,Nat.add_le_add hk hl,?_⟩
  change A.coeff i p.1 p.2.1*B.coeff p.1 j p.2.2=
    q^(k+l) • (A'.coeff i p.1 (hA.shape i p.1 p.2.1)*B'.coeff p.1 j (hB.shape p.1 j p.2.2))
  rw [ha',hb',pow_add,smul_mul_assoc,mul_smul_comm,smul_smul]

theorem add {A A' B B':ActualCountableColorPath I J Read}
    {hA:ActualOldNativeFixedCountableShape432 A A'}{hB:ActualOldNativeFixedCountableShape432 B B'}
    {q:ℂ}{d:ℕ}(ha:ActualNativeWaveDegree432 hA q d)(hb:ActualNativeWaveDegree432 hB q d):
    ActualNativeWaveDegree432 (hA.add hB) q d:=by
  intro i j p
  cases p with
  | inl p=>exact ha i j p
  | inr p=>exact hb i j p

theorem mono {A B:ActualCountableColorPath I J Read}{h:ActualOldNativeFixedCountableShape432 A B}
    {q:ℂ}{d e:ℕ}(hDE:d≤e)(ha:ActualNativeWaveDegree432 h q d):
    ActualNativeWaveDegree432 h q e:=by
  intro i j p
  obtain ⟨k,hk,hc⟩:=ha i j p
  exact ⟨k,hk.trans hDE,hc⟩

theorem adj {A B:ActualCountableColorPath I J Read}{h:ActualOldNativeFixedCountableShape432 A B}
    {q:ℂ}{d:ℕ}(ha:ActualNativeWaveDegree432 h q d):
    ActualNativeWaveDegree432 h.adj (star q) d:=by
  intro i j p
  obtain ⟨k,hk,hc⟩:=ha j i p
  refine ⟨k,hk,?_⟩
  change (A.coeff j i p)ᴴ=(star q)^k • (B.coeff j i (h.shape j i p))ᴴ
  rw [hc,Matrix.conjTranspose_smul,star_pow]

theorem scale {A B:ActualCountableColorPath I J Read}{h:ActualOldNativeFixedCountableShape432 A B}
    {q:ℂ}{d:ℕ}(ha:ActualNativeWaveDegree432 h q d)(c:ℂ):
    ActualNativeWaveDegree432 (h.scale c c) q d:=by
  intro i j p
  obtain ⟨k,hk,hc⟩:=ha i j p
  refine ⟨k,hk,?_⟩
  change c • A.coeff i j p=q^k • (c • B.coeff i j (h.shape i j p))
  rw [hc,smul_smul,smul_smul,mul_comm]
end ActualNativeWaveDegree432

theorem actualNativeWaveHalfStar432(z:ℂ):star (Complex.exp (star z/2))=Complex.exp (z/2):=by
  change (starRingEnd ℂ) (Complex.exp ((starRingEnd ℂ) z/2))=Complex.exp (z/2)
  rw [←Complex.exp_conj]
  simp
  rw [map_ofNat]

variable {n m:ℕ}[NeZero n][NeZero m]
local notation "Fine" => ActualOldNativeSpinSite432 n
local notation "Coarse" => ActualOldNativeSpinSite432 m
local notation "Comp" => ActualOldNativeSpinCompression432 n m
variable (S:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 m) Read)
local notation "refl" => ActualOldNativeFixedCountableShape432.refl
local instance : DecidableEq (ActualOldNativeSpinCompression432 n m) := Classical.decEq _
theorem actualNativeColorAFWaveDegree432(z:ℂ):
    ActualNativeWaveDegree432 (actualOldNativeAFShape432 (refl S) z 0) (Complex.exp (z/2)) 1:=by
  intro i j p
  cases i with
  | inl p0=>exact ⟨0,by decide,by simp [actualOldNativeColorAF432,actualOldNativeAFShape432]⟩
  | inr p0=>exact ⟨1,le_rfl,by simp [actualOldNativeColorAF432,actualOldNativeAFShape432,ActualOldNativeFixedCountableShape432.refl,ActualOldNativeFixedCountableShape432.adj];rfl⟩
theorem actualNativeColorAGWaveDegree432(z:ℂ):
    ActualNativeWaveDegree432 (actualOldNativeAGShape432 (refl S) z 0) (Complex.exp (z/2)) 1:=by
  intro i j p
  cases i with
  | inl p0=>exact ⟨1,le_rfl,by simp [actualOldNativeColorAG432,actualOldNativeAGShape432,ActualOldNativeFixedCountableShape432.refl];rfl⟩
  | inr p0=>exact ⟨0,by decide,by simp [actualOldNativeColorAG432,actualOldNativeAGShape432]⟩

theorem actualNativeColorAFWaveDegreeOfZero432(z w:ℂ)(hw:w=0):
    ActualNativeWaveDegree432 (actualOldNativeAFShape432 (refl S) z w) (Complex.exp (z/2)) 1:=by
  subst w
  exact actualNativeColorAFWaveDegree432 S z
theorem actualNativeColorAGWaveDegreeOfZero432(z w:ℂ)(hw:w=0):
    ActualNativeWaveDegree432 (actualOldNativeAGShape432 (refl S) z w) (Complex.exp (z/2)) 1:=by
  subst w
  exact actualNativeColorAGWaveDegree432 S z

variable (P B:ActualCountableColorPath (ActualOldNativeSpinSite432 n) (ActualOldNativeSpinSite432 n) Read)(H:ActualCountableColorPath (ActualOldNativeSpinSite432 m) (ActualOldNativeSpinSite432 m) Read)
theorem actualNativeColorGramWaveDegree432(z:ℂ):
    ActualNativeWaveDegree432 (actualOldNativeGramShape432 (refl S) (refl P) (refl B) (refl H) z 0) (Complex.exp (z/2)) 2:=by
  let q:=Complex.exp (z/2)
  have hRF:ActualNativeWaveDegree432 ((actualOldNativeAFShape432 (refl S) z 0).mul (refl B)) q 1:=
    (actualNativeColorAFWaveDegree432 S z).mul (ActualNativeWaveDegree432.refl B q)
  have hRFs:=((actualNativeColorAFWaveDegreeOfZero432 S (star z) (star (0:ℂ)) (star_zero _)).mul (ActualNativeWaveDegree432.refl B (Complex.exp (star z/2)))).adj
  rw [actualNativeWaveHalfStar432] at hRFs
  have hRGs:=(actualNativeColorAGWaveDegreeOfZero432 S (star z) (star (0:ℂ)) (star_zero _)).adj
  rw [actualNativeWaveHalfStar432] at hRGs
  have hHc:= (ActualNativeWaveDegree432.refl (ActualCountableColorPath.one:ActualCountableColorPath (ActualOldNativeSpinSite432 m) (ActualOldNativeSpinSite432 m) Read) q).add
    ((ActualNativeWaveDegree432.refl H q).scale (-1))
  unfold actualOldNativeGramShape432
  dsimp only
  exact ((hRF.mul (ActualNativeWaveDegree432.refl P q)).mul hRFs).add
    (((actualNativeColorAGWaveDegree432 S z).mul hHc).mul hRGs)

theorem actualNativeCompressionProductWaveDegree432(A:ActualCountableColorPath (ActualOldNativeSpinCompression432 n m) (ActualOldNativeSpinCompression432 n m) Read)(z ζ:ℂ):
    ActualNativeWaveDegree432
      (actualOldNativeCompressionProductShape432 (refl S) (refl P) (refl B) (refl H) (refl A) z 0 ζ ζ)
      (Complex.exp (z/2)) 2:=by
  let q:=Complex.exp (z/2)
  have hζ:=((ActualNativeWaveDegree432.refl (ActualCountableColorPath.one:ActualCountableColorPath (ActualOldNativeSpinCompression432 n m) (ActualOldNativeSpinCompression432 n m) Read) q).scale (-ζ)).mono (show 0≤2 by decide)
  exact ((actualNativeColorGramWaveDegree432 S P B H z).add hζ).mul (ActualNativeWaveDegree432.refl A q)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualNativeCompressionProductWaveDegree432
