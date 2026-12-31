import TargetReconstruction.Statements.LabelsFromPeriods
import TargetReconstruction.Current.Labels
import TargetReconstruction.Cone.OddCurrent
import TargetReconstruction.Cone.Turn
import TargetReconstruction.Current.Conserved

/-!
# What the label laws need from the stress tensor

`null_rot` and `star_rot` need five laws of the stress tensor only (`TurnLaws`). They hold with `QuarterAngles`, before the cone and before the conservation of the tensor:
`spin`, `mean`, `generator` are clauses of `CurrentLaws`; `star` follows from the definition of the tensor; `even` follows from the flux of the supercurrent and the parity.
So the two clauses come first, and then `StressFromCurrent` can be used as it is.
-/

namespace TargetReconstruction.LabelTurns
open Matrix Complex MeasureTheory Filter Paper Cone Cone.Words Function
open TargetReconstruction.Current (nulls)
open scoped Topology ContDiff ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}

/-- The laws of the stress tensor that are used for the rotations of the labels. -/
structure TurnLaws (o : Ops V) (G : Points V) (T : Fin 4 → Fin 4 → V) (S : Fin 4 → Fin 4 → V → V) (n : Fin 4 → Fin 4 → V → ℂ) : Prop where
  even : ∀ μ ν, IsNull G (o.par (T μ ν) - T μ ν)
  star : ∀ μ ν, IsNull G (o.star (T μ ν) - ((if μ = 3 then -1 else 1) * (if ν = 3 then -1 else 1) : ℂ) • T μ ν)
  spin : ∀ ρ σ k (i : Fin (k+1)) (u : Fin (k+1) → V) x, Function.Injective x →
    Tendsto (fun r => fluxOut (fun μ p => ((p - x i) ρ : ℂ) * G (k+2) (Fin.cons p x) (Fin.cons (T μ σ) u) - ((p - x i) σ : ℂ) * G (k+2) (Fin.cons p x) (Fin.cons (T μ ρ) u)) (x i) r) (𝓝[>] 0)
      (𝓝 (G (k+1) x (Function.update u i (S ρ σ (u i))) + n ρ σ (u i) * G k (fun j => x (i.succAbove j)) fun j => u (i.succAbove j)))
  mean : ∀ ρ σ v x, G 1 x (fun _ => S ρ σ v) = 0
  generator : ∀ ρ σ, ρ ≠ σ → ∀ A B : ℝ → SL2, A 0 = 1 → B 0 = 1 → (∀ t, A t ∈ {a : SL2 | a.val ∈ unitaryGroup (Fin 2) ℂ} ∧ B t ∈ {b : SL2 | b.val ∈ unitaryGroup (Fin 2) ℂ}) →
    (∀ i j, DifferentiableAt ℝ (fun t => (A t).val i j) 0 ∧ DifferentiableAt ℝ (fun t => (B t).val i j) 0) → (∀ t, Turns (A t) (B t) (planar ρ σ t)) →
    ∀ v k (i : Fin k) (u : Fin k → V) x, Function.Injective x →
      HasDerivAt (fun t : ℝ => G k x (Function.update u i (o.rot (A t,B t) v))) (G k x (Function.update u i (S ρ σ v))) 0

theorem _root_.TargetReconstruction.StressLaws.turn {T : Fin 4 → Fin 4 → V} {S : Fin 4 → Fin 4 → V → V} {n : Fin 4 → Fin 4 → V → ℂ} (L : StressLaws o G T S n) : TurnLaws o G T S n where
  even := fun μ ν => by
    have t : Turns (-1) (-1) 1 := by intro y; simp
    simpa [Matrix.one_apply, Ops.par, ite_smul] using L.tensor _ _ _ right t μ ν
  star := L.star
  spin := L.spin
  mean := L.mean
  generator := L.generator

namespace Laws

/-- The Pauli matrices and the identity are Hermitian. -/
private theorem conjSigma (ν : Fin 4) (α β : Fin 2) :
    conj (sigma ν β α) = sigma ν α β := by
  have negI : conj (-I) = I := by rw [map_neg, conj_I, neg_neg]
  fin_cases ν <;> fin_cases α <;> fin_cases β <;>
    first | exact map_zero (starRingEnd ℂ) | exact map_one (starRingEnd ℂ)
          | exact conj_I | exact negI | exact (show conj (-1) = -1 by rw [map_neg, map_one])

/-- Conjugating the ratio of weights gives one reflection sign for each index. -/
private theorem conjRatio (μ ν : Fin 4) :
    conj (weight μ / (8 * weight ν)) =
      ((if μ = 3 then -1 else 1) * (if ν = 3 then -1 else 1) : ℂ) *
        (weight μ / (8 * weight ν)) := by
  by_cases h : μ = 3 <;> by_cases g : ν = 3 <;> simp [weight, h, g, map_ofNat, neg_div, div_neg_eq_neg_div]

/-- Taking the adjoint exchanges the two variations after swapping the spinor indices. -/
theorem adjoint_of {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {j : (Field → ℂ) →ₗ[ℂ] V} {G : Points V} {z y : ℂ} (E : ∀ v, IsNull G (o.star (o.star v) - v)) (_ : Fin 4 → V →ₗ[ℂ] V) (δ : Fin 2 → V →ₗ[ℂ] V)
    (odd : ∀ μ α, o.par (currentOf j z y μ α) = -currentOf j z y μ α) (μ ν : Fin 4) :
    IsNull G (o.star (variationTensor o j δ z y μ ν) - ((if μ = 3 then -1 else 1) * (if ν = 3 then -1 else 1) : ℂ) • variationTensor o j δ z y μ ν) := by
  have adj (α β : Fin 2) :
      o.adjointVariation (δ β) (currentOf j z y μ α) =
        o.star (δ β (o.star (currentOf j z y μ α))) := by
    simp only [Ops.adjointVariation, LinearMap.neg_apply, LinearMap.comp_apply, odd, map_neg, neg_neg]
  apply same_iff.mpr
  intro k i u x hx
  rw [variationTensor, map_smulₛₗ, conjRatio, ← mul_smul]
  simp only [map_sum, map_smulₛₗ, map_add, adj, conjSigma, MultilinearMap.map_update_smul,
    MultilinearMap.map_update_sum, MultilinearMap.map_update_add]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  rw [eqSlot (E _) hx, add_comm]


/-- The labels in the limit of the flux around the point `i`. -/
def hit (o : Ops V) (D : V →ₗ[ℂ] V) {k : ℕ} (i : Fin k) (u : Fin k → V) : Fin k → V := fun n => if n < i then o.par (u n) else if n = i then D (u n) else u n

/-- The labels whose flux has the limit `update w i (D v)`. -/
def pre (o : Ops V) {k : ℕ} (i : Fin k) (w : Fin k → V) (v : V) : Fin k → V := fun n => if n < i then o.par (w n) else if n = i then v else w n

theorem hit_pre (o : Ops V) (D : V →ₗ[ℂ] V) {k : ℕ} (i : Fin k) (w : Fin k → V) (v : V) : hit o D i (pre o i w v) = update w i (D v) := by
  funext n
  rcases lt_trichotomy n i with h | h | h
  · simp [hit, pre, h, h.ne, twice]
  · subst h; simp [hit, pre]
  · simp [hit, pre, h.ne', not_lt.2 h.le]

theorem hit_par (o : Ops V) (D : V →ₗ[ℂ] V) {k : ℕ} (i : Fin k) (w : Fin k → V) (v : V) : hit o D i (o.par ∘ pre o i w v) = o.par ∘ update w i (o.par (D (o.par v))) := by
  funext n
  rcases lt_trichotomy n i with h | h | h
  · simp [hit, pre, h, h.ne, twice]
  · subst h; simp [hit, pre, twice]
  · simp [hit, pre, h.ne', not_lt.2 h.le]

variable {J : Fin 4 → V} {D : V →ₗ[ℂ] V}

/-- A relation for the correlations with the current gives the same relation for the limits of the flux. -/
theorem compare (f : ∀ k (u : Fin k → V) x, Injective x → ∀ i, Tendsto (fun r => boxFlux G J (x i) r x u) (𝓝[>] 0) (𝓝 (G k x (hit o D i u))))
    {k : ℕ} {x : Fin k → Space} (hx : Injective x) (i : Fin k) (u u' : Fin k → V) (c : ℂ)
    (h : ∀ μ p, p ∉ Set.range x → G (k+1) (Fin.cons p x) (Fin.cons (J μ) u') = c * G (k+1) (Fin.cons p x) (Fin.cons (J μ) u)) :
    G k x (hit o D i u') = c * G k x (hit o D i u) := by
  refine tendsto_nhds_unique (f k u' x hx i) (((f k u x hx i).const_mul c).congr' ?_)
  filter_upwards [Turn.Frame.avoid x (x i), self_mem_nhdsWithin] with r hr (h0 : 0 < r)
  unfold boxFlux
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mul_left_comm, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  have a := h m _ (hr m r (abs_of_pos h0) p)
  have b := h m _ (hr m (-r) (by rw [abs_neg, abs_of_pos h0]) p)
  exact ((congrArg₂ (· - ·) a b).trans (mul_sub _ _ _).symm).symm

theorem null (f : ∀ k (u : Fin k → V) x, Injective x → ∀ i, Tendsto (fun r => boxFlux G J (x i) r x u) (𝓝[>] 0) (𝓝 (G k x (hit o D i u)))) (v : V) (hv : IsNull G v) : IsNull G (D v) := by
  intro k i w x hx
  have h := compare f hx i (pre o i w v) (pre o i w v) 0 fun μ p hp => by
    have e : (Fin.cons (J μ) (pre o i w v) : Fin (k+1) → V) = update (Fin.cons (J μ) (pre o i w v)) i.succ v := by
      rw [← Fin.cons_update]; congr 1; exact (update_eq_self_iff.2 (by simp [pre])).symm
    rw [zero_mul, e]
    exact hv _ _ _ _ (Fin.cons_injective_iff.2 ⟨hp, hx⟩)
  rwa [hit_pre, zero_mul] at h

theorem parG' (E : QuarterAngles o G) {k : ℕ} {x : Fin k → Space} (hx : Injective x) (u : Fin k → V) : G k x (o.par ∘ u) = G k x u :=
  E.rotation k _ _ right x x hx (fun _ => centre _) u

theorem odd (E : QuarterAngles o G) (hJ : ∀ μ, o.par (J μ) = -J μ) (f : ∀ k (u : Fin k → V) x, Injective x → ∀ i, Tendsto (fun r => boxFlux G J (x i) r x u) (𝓝[>] 0) (𝓝 (G k x (hit o D i u)))) (v : V) :
    IsNull G (o.par (D v) + D (o.par v)) := by
  have g : ∀ v, IsNull G (o.par (D (o.par v)) + D v) := fun v k i w x hx => by
    have h := compare f hx i (pre o i w v) (o.par ∘ pre o i w v) (-1) fun μ p hp => by
      have hi := Fin.cons_injective_iff.2 ⟨hp, hx⟩
      rw [← parG' E hi (Fin.cons (J μ) (pre o i w v))]
      have e : (o.par ∘ Fin.cons (J μ) (pre o i w v) : Fin (k+1) → V) = Fin.cons ((-1:ℂ) • J μ) (o.par ∘ pre o i w v) := by
        rw [neg_one_smul, ← hJ]; funext n; refine Fin.cases rfl (fun _ => rfl) n
      have s := (G (k+1) (Fin.cons p x)).map_update_smul (Fin.cons (J μ) (o.par ∘ pre o i w v)) 0 (-1) (J μ)
      simp only [Fin.update_cons_zero, smul_eq_mul] at s
      rw [e, s]; ring
    rw [hit_par, hit_pre, parG' E hx] at h
    rw [MultilinearMap.map_update_add, h]; ring
  simpa [twice] using g (o.par v)

theorem scale (c : ℂ) {v : V} (h : IsNull G v) : IsNull G (c • v) := fun k i u x hx => by rw [MultilinearMap.map_update_smul, h k i u x hx, smul_zero]

/-- The adjoint variation of the current has even parity. -/
theorem evenAdj (E : QuarterAngles o G) (n : ∀ v, IsNull G v → IsNull G (D v)) (d : ∀ v, IsNull G (o.par (D v) + D (o.par v))) {a : V} (ha : o.par a = -a) :
    IsNull G (o.par (o.adjointVariation D a) - o.adjointVariation D a) ∧ IsNull G (o.par (D (o.star a)) - D (o.star a)) := by
  have sp : ∀ v, IsNull G (o.star (o.par v) - o.par (o.star v)) := fun v => by
    have h : IsConj (-1) (-1) := by
      ext i j
      simp [Matrix.one_apply, apply_ite]
    exact E.star_rot _ _ _ _ right h h v
  let q := (nulls G).mkQ
  have qz : ∀ {a : V}, IsNull G a ↔ q a = 0 := (Submodule.Quotient.mk_eq_zero (nulls G)).symm
  have s : q (o.par (o.star a)) = -q (o.star a) := by
    have h := qz.1 (sp a); rw [map_sub, sub_eq_zero, ha, map_neg, map_neg] at h; exact h.symm
  have b : q (o.par (D (o.star a))) = q (D (o.star a)) := by
    have h := qz.1 (n _ (qz.2 (show q (o.par (o.star a) + o.star a) = 0 by rw [map_add, s, neg_add_cancel])))
    have h' := qz.1 (d (o.star a))
    rw [map_add, map_add] at h
    rw [map_add] at h'
    exact (eq_neg_of_add_eq_zero_left h').trans (eq_neg_of_add_eq_zero_left h ▸ neg_neg _)
  have b' : IsNull G (o.par (D (o.star a)) - D (o.star a)) := qz.2 (by rw [map_sub, b, sub_self])
  refine ⟨?_, b'⟩
  have e : o.adjointVariation D a = o.star (D (o.star a)) := by simp [Ops.adjointVariation, ha]
  rw [e]
  have h := qz.1 (E.null_star _ b'); have h' := qz.1 (sp (D (o.star a)))
  rw [map_sub, map_sub] at h; rw [map_sub] at h'
  exact qz.2 (by rw [map_sub, ← sub_eq_zero.1 h', h])

end Laws

/-- **The five laws hold with the right angles only**, without the cone. -/
theorem turnLaws {o' : Ops (Field → ℂ)} {j : (Field → ℂ) →ₗ[ℂ] V} {d : Fin 4 → V →ₗ[ℂ] V} {δ : Fin 2 → V →ₗ[ℂ] V} {z y : ℂ} {R : Fin 4 → V} {S : Fin 4 → Fin 4 → V → V} {n : Fin 4 → Fin 4 → V → ℂ}
    (E : QuarterAngles o G) (t : TargetLabels o o' j) (f : UpperFluxLaws o G j δ z y) (c : CurrentLaws o G j d δ z y R S n) : TurnLaws o G (stressOf o j δ z y) S n := by
  have hJ : ∀ μ α, o.par (currentOf j z y μ α) = -currentOf j z y μ α := fun μ α => oddCurrentNode V o o' j z y t μ _
  have nu := fun α => Laws.null (o := o) (D := δ α) (f.flux α)
  have od := fun α => Laws.odd E (D := δ α) (fun μ => hJ μ α) (f.flux α)
  let q := (nulls G).mkQ
  have qz : ∀ {a : V}, IsNull G a ↔ q a = 0 := (Submodule.Quotient.mk_eq_zero (nulls G)).symm
  have ev : ∀ μ ν, q (o.par (variationTensor o j δ z y μ ν)) = q (variationTensor o j δ z y μ ν) := fun μ ν => by
    simp only [variationTensor, map_smul, map_sum, map_add]
    refine congrArg _ (Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_)
    have a := qz.1 (Laws.evenAdj E (nu β) (od β) (hJ μ α)).1
    have b := qz.1 (Laws.evenAdj E (nu α) (od α) (hJ μ β)).2
    rw [map_sub, sub_eq_zero] at a b
    rw [a, b]
  have st : ∀ μ ν, q (o.star (variationTensor o j δ z y μ ν)) = ((if μ = 3 then -1 else 1) * (if ν = 3 then -1 else 1) : ℂ) • q (variationTensor o j δ z y μ ν) := fun μ ν => by
    have h := qz.1 (Laws.adjoint_of E.star_star d δ hJ μ ν)
    rwa [map_sub, map_smul, sub_eq_zero] at h
  refine ⟨fun μ ν => qz.2 ?_, fun μ ν => qz.2 ?_, c.spin, c.mean, c.generator⟩
  · simp only [stressOf, map_sub, map_smul, map_add, ev, sub_self]
  · have h2 : (starRingEnd ℂ) (1/2) = 1/2 := by rw [map_div₀, map_one, map_ofNat]
    rw [map_sub, stressOf, map_smulₛₗ, map_add, h2]
    simp only [map_smul, map_add, st]
    rw [mul_comm (if ν = 3 then (-1:ℂ) else 1), ← smul_add, smul_comm, sub_self]

end
end TargetReconstruction.LabelTurns
