import XuGap.DottedTensorLaw

/-!
# The high dotted estimate follows from the very tensor carrying the middle weight
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}

variable [MeasurableSpace Λ] {B : SpinKinematics Z.action}
    {R : SpinSlots 1 5 →ₗ[ℂ] V} (A : SpinMultiplet C B R)
    {u : WeylPair} (hu : spinRay u 0 = 1)

def SpinMultiplet.oddStatistics : Prop :=
  ∀ v, A.act B.central v = -v → C.HasParity true v

theorem boostFactor_nat (n : ℕ) (E : ℝ) : (boostFactor E (1/2))^n =
    boostFactor E ((n:ℝ)/2) := by
  rw [boostFactor,boostFactor,← Complex.ofReal_pow,← Real.exp_nat_mul]
  congr 2
  ring

variable {n : ℕ} {D : SpinSlots 1 (n+1) →ₗ[ℂ] V}
    (h : A.dottedTensor D) (d : B.chargeLaw)

include h in
theorem SpinMultiplet.dottedTensor.weight :
    (SpinKinematics.frame d hu).component C ((n:ℝ)/2)
      (D (dottedPower n (conj u))) (D (dottedPower n (spinUnit 0))) := by
  apply A.weight
  intro E
  have b : B.matrix ((SpinKinematics.frame d hu).boost E).g u =
      (boostFactor E (1/2))⁻¹ • spinUnit 0 := (B.adapted_pair hu E).1
  rw [h]
  have e : dottedMap (B.matrix ((SpinKinematics.frame d hu).boost E).g) (conj u) =
      (boostFactor E (1/2))⁻¹ • spinUnit 0 := by
    simp only [dottedMap,LinearMap.coe_mk,AddHom.coe_mk,starRingEnd_self_apply,b,
      boostFactor,← Complex.ofReal_inv,conj_real_smul,spinUnit_real]
  rw [e,dottedPower_scale,inv_pow,boostFactor_nat,map_smul]

variable (o : A.oddStatistics) (hn : Odd n)

include h o hn in
theorem SpinMultiplet.dottedTensor.odd (v : SpinSlots 1 (n+1)) : C.HasParity true (D v) := by
  apply o
  rw [h.central,hn.neg_one_pow,neg_one_smul]

include h o hn d in
theorem SpinMultiplet.dottedTensor.top (z : ℂ) :
    C.oddTop ((n:ℝ)/2) (D (extremal 1 (n+1) z)) := by
  obtain ⟨c,hc,hc'⟩ := unit_spinor (spinLine_ne z)
  have ht := SpinMultiplet.dottedTensor.weight A hc' h d
  let r := (c:ℂ)^n
  have hr : r ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hc.ne')
  refine ⟨_,_,SpinKinematics.frame d hc',r⁻¹ • D (dottedPower n (spinUnit 0)),
    (h.odd A o hn _).scale _,?_⟩
  rw [conj_real_smul,dottedPower_scale,dottedPower_line,map_smul] at ht
  simpa only [r,inv_smul_smul₀ hr] using ht.scale r⁻¹

include o d in
theorem SpinMultiplet.dotted_high {k : ℕ} {L : SpinSlots 1 (2*k+4) →ₗ[ℂ] V}
    (a : A.dottedTensor (n := 2*k+3) L) (g : Λ) :
    C.dottedTerm k (A.act g (L (middleSlot k))) := by
  have e : Odd (2*k+3) := ⟨k+1,by omega⟩
  refine ⟨L,univ,isOpen_univ,univ_nonempty,a.range A g (LinearMap.mem_range_self L _),fun z _ => ?_⟩
  have h := a.top A d o e z
  rw [show ((↑(2*k+3:ℕ):ℝ)/2) = (k:ℝ)+3/2 by push_cast; ring] at h
  exact h

#print axioms XuGap.boostFactor_nat
#print axioms XuGap.SpinMultiplet.dottedTensor.weight
#print axioms XuGap.SpinMultiplet.dottedTensor.odd
#print axioms XuGap.SpinMultiplet.dottedTensor.top
#print axioms XuGap.SpinMultiplet.dotted_high

end XuGap
