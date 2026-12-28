import ShortPrice

/-! # Crude bound for the restored pair with the two site orders kept distinct -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Compose Continuum

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {g : Generators m}
    {Λ : Type*} {P : PointFamily m Λ} {q : Charges g P.grade}
    {w : Momentum} {r : ℝ}

variable {z : UniformGradient.Z} {v : ℂ} {ℓ : Fin 4 → Λ} {x : ℕ → ℝ → physicalSite q z w}

theorem short_point {V : ℝ → ℝ → H →L[ℂ] H} (A : Point s)
    (h : ∀ t K : ℝ, 1 ≤ K → ‖V t K‖ ≤ ‖A.block K‖) : shortPrice V := by
  have hA := A.nonneg
  refine ⟨A.cost*2^A.order,0,A.order,le_rfl,by positivity,Eventually.of_forall fun t K hk => ?_⟩
  have k := zero_lt_one.trans_le hk
  rw [zero_mul,Real.exp_zero,mul_one,mul_assoc,← mul_pow]
  exact (h t K hk).trans ((A.bound k).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (by linarith : 1+K ≤ 2*K) _) hA))

theorem short_correction (hx : siteComponents P ℓ v x) (i : Fin 8) (hi : i = 4 ∨ i = 5)
    {V : ℝ → ℝ → H →L[ℂ] H}
    (h : ∀ t e : ℝ, 0 < e → Tendsto
      (fun j => correctionSlot (cutAt s e) (x j (Real.exp (-t)/2)) (x j (-(Real.exp (-t)/2))) i)
      atTop (𝓝 (V t e))) : shortPrice V := by
  refine short_point (P.point (ℓ 1)) ?_
  intro t K hk
  have hp := zero_lt_one.trans_le hk
  apply le_of_tendsto (h t K hp).norm
  filter_upwards with j
  rcases hi with rfl|rfl
  · change ‖cutAt s K (firstSite v (x j (Real.exp (-t)/2)) 4)‖ ≤ _
    rw [first_component P ℓ hx]
    exact site_single_bound g q.positive (P.point (ℓ 1)) hp _ j
  change ‖cutAt s K (secondSite v (x j (-(Real.exp (-t)/2))) 5)‖ ≤ _
  rw [second_component P ℓ hx]
  exact site_single_bound g q.positive (P.point (ℓ 1)) hp _ j

theorem short_restored (loc : P.Local g q.positive hookTests)
    (hw : w 0 = 0) (hu : ‖w‖ = 1) (hx : siteComponents P ℓ v x)
    (ha : P.parity (ℓ 1) = true) (i : Fin 8) (hi : i = 4 ∨ i = 5) :
    shortPrice (fun t e => inwardWord x e i t) := by
  choose X _ lX using fun t : ℝ => heat_ordered (q := q) loc hw hu (Real.exp_pos (-t))
    (ℓ (siteTag i false)) (ℓ (siteTag i true))
  choose Y _ lY using fun t : ℝ => heat_slot hw hu hx ha (Real.exp_pos (-t)) i hi
  have k := short_combine (short_ordered (q := q) (X:=X) loc hw hu
    (ℓ (siteTag i false)) (ℓ (siteTag i true))
    (fun t e he => lX t e (zero_lt_one.trans_le he))) (short_correction hx i hi lY) v
  obtain ⟨C,N,n,hN,hC,hk⟩ := k
  refine ⟨C,N,n,hN,hC,?_⟩
  filter_upwards [hk] with t ht
  intro e he
  have he' := zero_lt_one.trans_le he
  have l : Tendsto (siteBlock 0 x x e i (Real.exp (-t))) atTop (𝓝 (X t e + v • Y t e)) := by
    refine ((lX t e he').add ((lY t e he').const_smul v)).congr fun j => ?_
    let r := Real.exp (-t)
    have h := restore_slots (cutAt s e) (x j (r/2)) (x j (-(r/2))) v i
    change cutAt s e (siteWord 0 x x i r j) =
      cutAt s e (firstSite v (x j (r/2)) i * secondSite v (x j (-(r/2))) i) + _ at h
    rw [first_component P ℓ hx,second_component P ℓ hx] at h
    exact h.symm
  rw [inwardWord,l.limUnder_eq]
  exact ht e he

omit [CompleteSpace H] in
theorem short_sum {X Y : ℝ → ℝ → H →L[ℂ] H} (hx : shortPrice X) (hy : shortPrice Y) :
    shortPrice (fun t e => X t e + Y t e) := by
  have h := short_combine hx hy 1
  simp only [one_smul] at h
  exact h

theorem short_pair (loc : P.Local g q.positive hookTests)
    (hw : w 0 = 0) (hu : ‖w‖ = 1) (hx : siteComponents P ℓ v x)
    (ha : P.parity (ℓ 1) = true) : shortPrice (fun t K => inwardU x K t) :=
  short_sum (X := fun t K => inwardWord x K 4 t) (Y := fun t K => inwardWord x K 5 t)
    (short_restored (P:=P) (q:=q) (x:=x) loc hw hu hx ha 4 (.inl rfl))
    (short_restored (P:=P) (q:=q) (x:=x) loc hw hu hx ha 5 (.inr rfl))

#print axioms XuGap.EnergyUnits.short_sum
#print axioms XuGap.EnergyUnits.short_point
#print axioms XuGap.EnergyUnits.short_correction
#print axioms XuGap.EnergyUnits.short_restored
#print axioms XuGap.EnergyUnits.short_pair

end EnergyUnits
end XuGap
