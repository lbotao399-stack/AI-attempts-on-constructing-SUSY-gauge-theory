import PhysicalSector.SuperValues

/-! Successive real Maxwell amplitudes may be replaced by arbitrary
central even generators. Each substitution uses the polynomial identity
before the next parameter is varied. -/
noncomputable section
open LatticeGap LatticeDag.RingSplit.FreeModel
namespace PhysicalSector

set_option maxHeartbeats 550000 in
theorem read_amplitudes (p : Raw) (o : Factor → Alg)
    (h : ∀ A, Maxwell A → FreeAlgebra.lift ℂ
      (fun b => algebraMap ℂ Alg (gaugeJet A b) + o b) p = 0)
    {m : ℕ} {B : Fin m → Fin 4 → R4 → Fin 3 → ℝ} (hB : ∀ i, Maxwell (B i)) (v : Fin m → Lett)
    (s : Finset (Fin m)) (A : Fin 4 → R4 → Fin 3 → ℝ) (hA : Maxwell A) :
    FreeAlgebra.lift ℂ (fun b => algebraMap ℂ Alg (gaugeJet A b) +
      ev (∑ j ∈ s, gaugeJet (B j) b • v j) + o b) p = 0 := by
  induction s using Finset.induction_on generalizing A with
  | empty => simpa using h A hA
  | @insert i s hi ih =>
    let f := fun b => algebraMap ℂ Alg (gaugeJet A b) +
      ev (∑ j ∈ s, gaugeJet (B j) b • v j) + o b
    let g := fun b => algebraMap ℂ Alg (gaugeJet (B i) b)
    have z (t : ℝ) : FreeAlgebra.lift ℂ (fun b => f b + g b * algebraMap ℂ Alg t) p = 0 := by
      have e : (fun b => f b + g b * algebraMap ℂ Alg t) = fun b =>
          algebraMap ℂ Alg (gaugeJet (A + t • B i) b) +
          ev (∑ j ∈ s, gaugeJet (B j) b • v j) + o b := by
        funext b
        dsimp only [f, g]
        rw [gaugeJet_add hA (hB i), mul_comm (t:ℂ), map_add, map_mul]
        abel
      rw [e]
      exact ih _ (hA.add ((hB i).smul t))
    have e : (fun b => f b + g b * ev (v i)) = fun b =>
        algebraMap ℂ Alg (gaugeJet A b) +
        ev (∑ j ∈ insert i s, gaugeJet (B j) b • v j) + o b := by
      funext b
      dsimp only [f,g]
      rw [Finset.sum_insert hi, map_add, map_smul, Algebra.smul_def]
      abel
    rw [← e]
    exact central_substitution p f g z _ (even_central _)

theorem free_super_values (p : Raw)
    (h : ∀ Φ : Smooth, Φ.Free → FreeAlgebra.lift ℂ (stripped Φ 0) p = 0)
    {m n : ℕ} {B : Fin m → Fin 4 → R4 → Fin 3 → ℝ} (hB : ∀ i, Maxwell (B i)) (v : Fin m → Lett)
    {u : Fin n → Fin 4 → R4 → Fin 3 → ℂ} (hu : ∀ i, Weyl (u i)) (w : Fin n → Lett) :
    FreeAlgebra.lift ℂ (fun b => (ev (∑ j, gaugeJet (B j) b • v j) : Alg) +
      od (∑ j, weylJet (u j) b • w j)) p = 0 := by
  have e := read_amplitudes p (oddRead u w) (fun _ hA => read_free p h hu w hA)
    hB v Finset.univ _ Maxwell.zero
  simpa only [oddRead, gaugeJet_zero, map_zero, zero_add] using e

theorem finite_reading (p : Raw) :
    ∃ s : Finset Factor, ∀ f g : Factor → Alg, (∀ b ∈ s, f b = g b) →
      FreeAlgebra.lift ℂ f p = FreeAlgebra.lift ℂ g p := by
  induction p using FreeAlgebra.induction with
  | grade0 r => exact ⟨∅, fun _ _ _ => by rw [AlgHom.commutes, AlgHom.commutes]⟩
  | grade1 b =>
    refine ⟨{b}, fun f g he => ?_⟩
    rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, he b (by simp)]
  | mul x y hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨t, ht⟩ := hy
    refine ⟨s ∪ t, fun f g he => ?_⟩
    rw [map_mul, map_mul, hs f g (fun b hb => he b (Finset.mem_union_left _ hb)),
      ht f g (fun b hb => he b (Finset.mem_union_right _ hb))]
  | add x y hx hy =>
    obtain ⟨s, hs⟩ := hx
    obtain ⟨t, ht⟩ := hy
    refine ⟨s ∪ t, fun f g he => ?_⟩
    rw [map_add, map_add, hs f g (fun b hb => he b (Finset.mem_union_left _ hb)),
      ht f g (fun b hb => he b (Finset.mem_union_right _ hb))]

#print axioms PhysicalSector.read_amplitudes
#print axioms PhysicalSector.free_super_values
#print axioms PhysicalSector.finite_reading
end PhysicalSector
