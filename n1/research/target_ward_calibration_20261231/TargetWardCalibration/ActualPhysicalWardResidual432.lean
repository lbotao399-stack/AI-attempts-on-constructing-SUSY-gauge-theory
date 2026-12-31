import TargetWardCalibration.ActualPhysicalWardColumns432

/-! Actual fixed-period local algebra is applied to the original
physical level-zero current on ordinary derivative profiles.
The q-reference seven-row residual follows by literal finite
stencil equality and expectation linearity. -/
namespace ChargeCalibration
open LatticeGap LatticeDag GoT XuGap.ActualFiniteSU2OverlapU01 Filter Topology
open scoped BigOperators ComplexConjugate
noncomputable section

/-- Remove the ONE physical mesh factor from a stripped derivative
profile. This identity is applied to the same physical raw current,
rather than to a renormalized field coefficient. -/
theorem physicalCurrent_strip (tr : Trajectory) (i N q : ℕ) (C : ActualMinColumns)
    (t h : ℝ) (u : Plane) (μ α : Fin 4) (f : Test) (ν : Fin 4) :
    physicalCurrentSmear tr i N C t h u μ α (profile [ν] f) =
      ((tr.a q:ℂ)⁻¹) • physicalCurrentSmear tr i N C t h u μ α
        ((tr.a q:ℂ) • profile [ν] f) := by
  unfold physicalCurrentSmear
  rw [rawSmear_smul_profile,smul_smul,inv_mul_cancel₀
    (Complex.ofReal_ne_zero.mpr (tr.a_pos q).ne'),one_smul]

/-- Expectation is linear in the actual current slot in its given
order, including the undivided physical denominator. -/
theorem expect_one_current_expand {n : ℕ} [NeZero n] (β m : ℝ)
    (A B Z : Config n → Obs n) (c d : ℂ)
    (hA : A ∈ Compact.Good n) (hB : B ∈ Compact.Good n) (hZ : Z ∈ Compact.Good n) :
    expect β m ((c • A+d • B)*Z) =
      c*expect β m (A*Z)+d*expect β m (B*Z) := by
  have ha := (Compact.Good n).smul_mem c (Compact.good_mul hA hZ)
  have hb := (Compact.Good n).smul_mem d (Compact.good_mul hB hZ)
  rw [add_mul,smul_mul_assoc,smul_mul_assoc,Compact.expect_add β m ha hb,
    Compact.expect_smul,Compact.expect_smul]

/-- All finite readings below use the same physical A, same
current family, same actual normalized bilinears and spectator. -/
abbrev ConfigObs (tr : Trajectory) (i N : ℕ) :=
  Config (tr.size i N) → Obs (tr.size i N)

def derivativeCurrentCombination (tr : Trajectory) (i N q : ℕ)
    (C : ActualMinColumns) (t h : ℝ) (profiles : CalibrationProfile→Test)
    (μ α : Fin 4) (p : CalibrationProfile) (z : Plane) : ConfigObs tr i N :=
  (z 0 / (tr.a q:ℂ)) • qRefSlotField tr i N q C t h profiles ⟨.current .S μ α,p⟩ +
    (z 1 / (tr.a q:ℂ)) • qRefSlotField tr i N q C t h profiles ⟨.current .T μ α,p⟩

theorem physicalDerivativeCurrent_eq {tr : Trajectory} {i N q : ℕ}
    {L a0 : ℝ} (A : ActualRestrictedCurrent ℕ L a0) (hL : 0<L)
    (j : ℕ) (hmesh : ∀ s,A.mesh j s=tr.a s) (hN : q≤N)
    (t h : ℝ) (μ α ν : Fin 4) (P : ActualCalibrationProfiles)
    (p : CalibrationProfile) (f : Test)
    (hp : P.read (tr.a q) p = (tr.a q:ℂ) • profile [ν] f) :
    physicalCurrentSmear tr i N (A.full j) t h (A.u j) μ α (profile [ν] f) =
      derivativeCurrentCombination tr i N q (A.full j) t h (P.read (tr.a q))
        μ α p (A.coeff j q) := by
  rw [physicalCurrent_strip tr i N q (A.full j) t h (A.u j) μ α f ν ,← hp,
    physicalCurrent_eq_qCombination A hL j hmesh hN]
  simp [derivativeCurrentCombination,smul_add,smul_smul,div_eq_mul_inv,mul_comm]

theorem physicalReflectedDerivative_eq {tr : Trajectory} {i N q : ℕ}
    {L a0 : ℝ} (A : ActualRestrictedCurrent ℕ L a0) (hL : 0<L)
    (H : RealCurrentSteps A) (j : ℕ) (hmesh : ∀ s,A.mesh j s=tr.a s) (hN : q≤N)
    (t h : ℝ) (μ α ν : Fin 4) (P : ActualCalibrationProfiles)
    (p : CalibrationProfile) (f : Test)
    (hp : P.read (tr.a q) p = (tr.a q:ℂ) • profile [ν] f) :
    physicalCurrentSmear tr i N (A.full j) t h (conjugatePlane (A.u j)) μ α (profile [ν] f) =
      derivativeCurrentCombination tr i N q (A.full j) t h (P.read (tr.a q))
        μ α p (conjugatePlane (A.coeff j q)) := by
  have h := physicalDerivativeCurrent_eq (i := i) (reflectedRestricted A) hL j hmesh hN
    t h μ α ν P p f hp
  rw [reflectedRestricted_coeff A H] at h
  simpa [reflectedRestricted] using h

/-- One nested ordered word has both ordinary current derivatives,
with the reflected physical current first and the two bilinears
last. This is the finite source of PhysicalCharges (6). -/
def physicalNestedWord (tr : Trajectory) (i N q : ℕ) (C : ActualMinColumns)
    (t h : ℝ) (u : Plane) (P : ActualCalibrationProfiles) (ν μ : Fin 4) (second : Bool) : ℂ :=
  expect (tr.β i N) (tr.m i N)
    (physicalCurrentSmear tr i N C t h (conjugatePlane u) ν 3
      (profile [ν] (if second then P.f2 else P.f1)) *
      physicalCurrentSmear tr i N C t h u μ 0 (profile [μ] P.f) *
      (qRefSlotField tr i N q C t h (P.read (tr.a q)) ⟨.B1,.g⟩ *
       qRefSlotField tr i N q C t h (P.read (tr.a q)) ⟨.B2,.gp⟩))

/-- Exact finite expansion of the physical nested word. It restores
1/a_q at both current slots; there is no normalization of the two
bilinear spectators and no odd exchange. -/
theorem physicalNestedWord_eq {tr : Trajectory} {i N q : ℕ}
    {L a0 : ℝ} (A : ActualRestrictedCurrent ℕ L a0) (hL : 0<L) (H : RealCurrentSteps A)
    (j : ℕ) (hmesh : ∀ s,A.mesh j s=tr.a s) (hN : q≤N)
    (t h : ℝ) (P : ActualCalibrationProfiles) (ν μ : Fin 4) (second : Bool) :
    physicalNestedWord tr i N q (A.full j) t h (A.u j) P ν μ second =
      (↑((tr.a q)⁻¹^2):ℂ) *
       (conj (A.coeff j q 0)*A.coeff j q 0 *
          qRefWordRead tr i N q (A.full j) t h (P.read (tr.a q)) (nestedWord .S .S ν μ second) +
        conj (A.coeff j q 0)*A.coeff j q 1 *
          qRefWordRead tr i N q (A.full j) t h (P.read (tr.a q)) (nestedWord .S .T ν μ second) +
        conj (A.coeff j q 1)*A.coeff j q 0 *
          qRefWordRead tr i N q (A.full j) t h (P.read (tr.a q)) (nestedWord .T .S ν μ second) +
        conj (A.coeff j q 1)*A.coeff j q 1 *
          qRefWordRead tr i N q (A.full j) t h (P.read (tr.a q)) (nestedWord .T .T ν μ second)) := by
  let p : CalibrationProfile := if second then .df2 ν else .df1 ν
  have hp : P.read (tr.a q) p = (tr.a q:ℂ) • profile [ν] (if second then P.f2 else P.f1) := by
    cases second <;> rfl
  have h1 := physicalReflectedDerivative_eq (i := i) A hL H j hmesh hN t h ν 3 ν P p _ hp
  have h2 := physicalDerivativeCurrent_eq (i := i) A hL j hmesh hN t h μ 0 μ P (.df μ) P.f rfl
  unfold physicalNestedWord
  rw [h1,h2]
  unfold derivativeCurrentCombination
  rw [expect_two_current_expand _ _ _ _ _ _ _ _ _ _ _
    (qRefSlotField_good_actual _ _ _ _ _ _ _ _ _)
    (qRefSlotField_good_actual _ _ _ _ _ _ _ _ _)
    (qRefSlotField_good_actual _ _ _ _ _ _ _ _ _)
    (qRefSlotField_good_actual _ _ _ _ _ _ _ _ _)
    (Compact.good_mul (qRefSlotField_good_actual _ _ _ _ _ _ _ _ _)
      (qRefSlotField_good_actual _ _ _ _ _ _ _ _ _))]
  simp only [qRefWordRead,nestedWord,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
    mul_one,p,conjugatePlane_apply,div_eq_mul_inv,Complex.ofReal_pow,Complex.ofReal_inv]
  simp only [mul_assoc,Pi.mul_def]
  ring

end
end ChargeCalibration


namespace ChargeCalibration
open LatticeGap LatticeDag GoT XuGap.ActualFiniteSU2OverlapU01 Filter Topology
open scoped BigOperators ComplexConjugate
noncomputable section

def physicalDivergenceRead (tr : Trajectory) (i N q : ℕ) (C : ActualMinColumns)
    (t h : ℝ) (u : Plane) (P : ActualCalibrationProfiles) : ℂ :=
  ∑ μ : Fin 4, expect (tr.β i N) (tr.m i N)
    (physicalCurrentSmear tr i N C t h u μ 0 (profile [μ] P.g) *
      qRefSlotField tr i N q C t h (P.read (tr.a q)) ⟨.current .T 3 3,.gp⟩)

theorem physicalDivergence_eq {tr : Trajectory} {i N q : ℕ}
    {L a0 : ℝ} (A : ActualRestrictedCurrent ℕ L a0) (hL : 0<L)
    (j : ℕ) (hmesh : ∀ s,A.mesh j s=tr.a s) (hN : q≤N)
    (t h : ℝ) (P : ActualCalibrationProfiles) :
    physicalDivergenceRead tr i N q (A.full j) t h (A.u j) P =
      (↑((tr.a q)⁻¹):ℂ) *
      (A.coeff j q 0 * yDivergence (qRefWordRead tr i N q (A.full j) t h (P.read (tr.a q))) .S +
       A.coeff j q 1 * yDivergence (qRefWordRead tr i N q (A.full j) t h (P.read (tr.a q))) .T) := by
  unfold physicalDivergenceRead yDivergence
  simp_rw [physicalDerivativeCurrent_eq (i := i) A hL j hmesh hN t h _ 0 _ P (.dg _) P.g rfl,
    derivativeCurrentCombination,
    expect_one_current_expand _ _ _ _ _ _ _
      (qRefSlotField_good_actual _ _ _ _ _ _ _ _ _)
      (qRefSlotField_good_actual _ _ _ _ _ _ _ _ _)
      (qRefSlotField_good_actual _ _ _ _ _ _ _ _ _)]
  simp only [divergenceWord,qRefWordRead,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    div_eq_mul_inv,Complex.ofReal_inv,Finset.sum_add_distrib,← Finset.mul_sum,Pi.mul_def]
  ring

def physicalNestedFlux (tr : Trajectory) (i N q : ℕ) (C : ActualMinColumns)
    (t h : ℝ) (u : Plane) (P : ActualCalibrationProfiles) : ℂ :=
  ∑ ν : Fin 4, ∑ μ : Fin 4,
    (physicalNestedWord tr i N q C t h u P ν μ false -
      physicalNestedWord tr i N q C t h u P ν μ true)

theorem sum_nested_four_terms {α β : Type*} [Fintype α] [Fintype β]
    (a c₁ c₂ c₃ c₄ : ℂ) (f₁ f₂ f₃ f₄ : α → β → Bool → ℂ) :
    (∑ i, ∑ j, (a*(c₁*f₁ i j false+c₂*f₂ i j false+c₃*f₃ i j false+c₄*f₄ i j false)-
      a*(c₁*f₁ i j true+c₂*f₂ i j true+c₃*f₃ i j true+c₄*f₄ i j true))) =
      a*(c₁*(∑ i, ∑ j, (f₁ i j false-f₁ i j true))+
        c₂*(∑ i, ∑ j, (f₂ i j false-f₂ i j true))+
        c₃*(∑ i, ∑ j, (f₃ i j false-f₃ i j true))+
        c₄*(∑ i, ∑ j, (f₄ i j false-f₄ i j true))) := by
  calc
    _ = ∑ i, ∑ j, a*(c₁*(f₁ i j false-f₁ i j true)+
      c₂*(f₂ i j false-f₂ i j true)+c₃*(f₃ i j false-f₃ i j true)+
      c₄*(f₄ i j false-f₄ i j true)) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = _ := by
      simp only [← Finset.mul_sum,Finset.sum_add_distrib]

theorem physicalNestedFlux_eq {tr : Trajectory} {i N q : ℕ}
    {L a0 : ℝ} (A : ActualRestrictedCurrent ℕ L a0) (hL : 0<L) (H : RealCurrentSteps A)
    (j : ℕ) (hmesh : ∀ s,A.mesh j s=tr.a s) (hN : q≤N)
    (t h : ℝ) (P : ActualCalibrationProfiles) :
    physicalNestedFlux tr i N q (A.full j) t h (A.u j) P =
      (↑((tr.a q)⁻¹^2):ℂ) * columnFlux (A.coeff j q)
        (rawReadings (qRefWordRead tr i N q (A.full j) t h (P.read (tr.a q)))) := by
  unfold physicalNestedFlux
  simp_rw [physicalNestedWord_eq A hL H j hmesh hN t h P]
  exact sum_nested_four_terms (↑((tr.a q)⁻¹^2):ℂ)
    (conj (A.coeff j q 0) * A.coeff j q 0)
    (conj (A.coeff j q 0) * A.coeff j q 1)
    (conj (A.coeff j q 1) * A.coeff j q 0)
    (conj (A.coeff j q 1) * A.coeff j q 1)
    (fun ν μ b => qRefWordRead tr i N q (A.full j) t h (P.read (tr.a q)) (nestedWord .S .S ν μ b))
    (fun ν μ b => qRefWordRead tr i N q (A.full j) t h (P.read (tr.a q)) (nestedWord .S .T ν μ b))
    (fun ν μ b => qRefWordRead tr i N q (A.full j) t h (P.read (tr.a q)) (nestedWord .T .S ν μ b))
    (fun ν μ b => qRefWordRead tr i N q (A.full j) t h (P.read (tr.a q)) (nestedWord .T .T ν μ b))

/-- Physical bilinear derivative read: ordinary ∂ on B is
minus ordinary ∂ on its test; the Z template already has this sign
and the literal old t tensor. Only one inverse mesh factor. -/
def physicalBilinearDerivativeRead (tr : Trajectory) (i N q : ℕ) (C : ActualMinColumns)
    (t h : ℝ) (P : ActualCalibrationProfiles) : ℂ :=
  (↑((tr.a q)⁻¹):ℂ) * yZ (qRefWordRead tr i N q C t h (P.read (tr.a q)))

/-- Actual original same-period physical local algebra source (6).
Both residual limits here are on the original level-zero current
with ordinary profile derivatives and the selected physical
bilinears. No Ward equation on an unrelated q-frame is assumed. -/
structure ActualPhysicalLocalResidual {tr : Trajectory} {i : ℕ} {c : ℕ → ℕ} {L a0 : ℝ}
    (A : ActualRestrictedCurrent ℕ L a0) (q : ℕ) (t h : ℕ → ℝ)
    (P : ActualCalibrationProfiles) (a : ℝ) : Prop where
  conservation : Tendsto (fun j => physicalDivergenceRead tr i (c j) q (A.full j)
    (t (c j)) (h (c j)) (A.u j) P) atTop (𝓝 0)
  action : Tendsto (fun j => physicalNestedFlux tr i (c j) q (A.full j)
    (t (c j)) (h (c j)) (A.u j) P -
      (a:ℂ)*physicalBilinearDerivativeRead tr i (c j) q (A.full j)
        (t (c j)) (h (c j)) P) atTop (𝓝 0)

/-- Native q-reference Ward residual producer from the original
physical-local source by exact finite stencil identities. Only the
finitely many cutoffs N<q are ignored; no interchange of q limit. -/
theorem actualColumnWard_from_physical {tr : Trajectory} {i : ℕ} {c : ℕ → ℕ} {L a0 : ℝ}
    (A : ActualRestrictedCurrent ℕ L a0) (hL : 0<L) (H : RealCurrentSteps A)
    (q : ℕ) (t h : ℕ → ℝ) (P : ActualCalibrationProfiles) (a : ℝ)
    (hmesh : ∀ j s,A.mesh j s=tr.a s)
    (columns : ℕ → ActualMinColumns) (hc : StrictMono c)
    (hcol : ∀ j,A.full j=columns (c j))
    (V : ActualPhysicalLocalResidual (tr:=tr) (i:=i) (c:=c) A q t h P a) :
    ActualColumnWardResiduals (tr.a q) a (fun j => A.coeff j q)
      (finiteReadings tr i q c columns t h (P.read (tr.a q))) := by
  have hcut : ∀ᶠ j in atTop, q≤c j := hc.tendsto_atTop.eventually (eventually_ge_atTop q)
  constructor
  · apply V.conservation.congr'
    filter_upwards [hcut] with j hj
    rw [physicalDivergence_eq A hL j (hmesh j) hj,hcol j]
    rfl
  · apply V.action.congr'
    filter_upwards [hcut] with j hj
    rw [physicalNestedFlux_eq A hL H j (hmesh j) hj,hcol j]
    unfold physicalBilinearDerivativeRead finiteReadings rawReadings
    push_cast
    ring

end
end ChargeCalibration

