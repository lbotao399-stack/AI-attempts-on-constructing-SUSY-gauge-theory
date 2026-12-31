import Recon.Proof.WedgeExchange
import Recon.Proof.Rotations

/-! The rotation argument of `Recon.wedgeExchange_of` with a prescribed Euclidean
exchange identity and a holomorphic conclusion. -/

namespace TargetReconstruction.Flux.Exchange
open Filter Complex GoT LatticeGap LatticeDag LatticeDag.FieldNodes Recon Recon.Wedge
open scoped Topology
noncomputable section

variable {n : ℕ} {e : Fin 3 → ℝ} {θ : ℝ}

/-- A Euclidean configuration lies in both the rotated tube and the exchanged tube. -/
theorem swappedWitness (he : ∑ s, e s ^ 2 = 1) {i j : Fin n} (ij : i.val + 1 = j.val)
    (sp : 0 < Real.sin θ) (cp : 0 < Real.cos θ) :
    ∃ x : Fin n → E4, planeRot e θ (euclid x) ∈ tube n ∧
      euclid x ∘ Equiv.swap i j ∈ tube n := by
  let σ := Equiv.swap i j
  let L : ℝ := 2 / Real.sin θ
  let x : Fin n → E4 := line e (fun a => ((σ a).val : ℝ)) fun a => if a.val ≤ i.val then 0 else L
  refine ⟨x, ?_⟩
  constructor
  · refine line_mem he _ _ fun a b ab => ?_
    have c1 := Real.cos_le_one θ
    by_cases ai : a = i
    · subst ai
      obtain rfl : b = j := Fin.ext (by omega)
      have e1 : Real.sin θ * L = 2 := by simp only [L]; field_simp
      have : (b.val : ℝ) = a.val + 1 := by exact_mod_cast ij.symm
      simp only [σ, Equiv.swap_apply_left, Equiv.swap_apply_right, le_refl, if_true, if_neg (show ¬ b.val ≤ a.val by omega), e1, this]
      nlinarith
    · have ts : (σ a).val < (σ b).val := by
        simp only [σ, Equiv.swap_apply_def, Fin.ext_iff] at ai ⊢
        split_ifs <;> omega
      have ts' : ((σ a).val : ℝ) < (σ b).val := by exact_mod_cast ts
      have ls : (if a.val ≤ i.val then 0 else L) ≤ if b.val ≤ i.val then 0 else L := by
        have L0 : 0 ≤ L := by positivity
        rw [Fin.ext_iff] at ai
        split_ifs <;> first | omega | exact L0 | exact le_rfl
      have := mul_lt_mul_of_pos_left ts' cp
      have := mul_le_mul_of_nonneg_left ls sp.le
      linarith
  · refine mem_of_time (fun a s => by simp [euclid, Fin.succ_ne_zero]) fun a b ab => ?_
    have : (a.val : ℝ) < b.val := by exact_mod_cast (by omega : a.val < b.val)
    simpa [euclid, x, line, σ] using this

variable {Label : Type} [AddCommGroup Label] [Module ℂ Label]

/-- A single holomorphic function realizes the two prescribed label orders near the wedge. -/
theorem wedge {S : Schwinger Label} {G : Points Label} {o : Ops Label}
    (ax : Axioms S G o) (W : (Fin n → Label) → (Fin n → Fin 4 → ℂ) → ℂ)
    (dW : ∀ V, DifferentiableOn ℂ (W V) (tube n))
    (hW : ∀ V (x : Fin n → E4), (∀ i j, i < j → x i 0 < x j 0) → W V (euclid x) = G n x V)
    {i j : Fin n} (ij : i.val + 1 = j.val) (V R : Fin n → Label)
    (st : ∀ y, Function.Injective y → G n y V = G n (y ∘ Equiv.swap i j) R)
    (he : ∑ s, e s ^ 2 = 1) {C : Set (Fin n → Fin 4 → ℂ)}
    (hC : IsCompact C) (sub : C ⊆ atWedge e i j) :
    ∃ N, IsOpen N ∧ C ⊆ N ∧ ∃ E : (Fin n → Fin 4 → ℂ) → ℂ, DifferentiableOn ℂ E N ∧
      (∀ p ∈ N, p ∈ tube n → E p = W V p) ∧
      ∀ p ∈ N, p ∘ Equiv.swap i j ∈ tube n → E p = W R (p ∘ Equiv.swap i j) := by
  obtain ⟨θ, t0, t1, hθ⟩ := angle he ij hC sub
  obtain ⟨A, B, uA, uB, rot⟩ := planeRotation e he θ
  have sp : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi t0 (by linarith)
  have cp : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, t1⟩
  let V' : Fin n → Label := fun j => o.rot (A, B) (V j)
  let N : Set (Fin n → Fin 4 → ℂ) := {p | planeRot e θ p ∈ tube n}
  have oN : IsOpen N := tube_open.preimage rot_diff.continuous
  have dE : DifferentiableOn ℂ (fun p => W V' (planeRot e θ p)) N := (dW V').comp rot_diff.differentiableOn fun _ h => h
  -- the value at Euclidean points
  have val (y : Fin n → E4) (hy : euclid y ∈ N) (inj : Function.Injective y) : W V' (planeRot e θ (euclid y)) = G n y V := by
    obtain ⟨x', h1, h2⟩ := rot n y
    have m : euclid x' ∈ tube n := by rw [h2]; exact hy
    rw [← h2, hW V' x' (ordered m)]
    exact ax.rot.covariant n A B uA uB y x' inj h1 V
  refine ⟨N, oN, fun p hp => hθ p hp, _, dE, fun p hp ht => ?_, fun p hp ht => ?_⟩
  · -- the first order
    have x0 : euclid (line e (fun a : Fin n => (a.val : ℝ)) 0) ∈ N ∩ tube n := by
      refine ⟨line_mem he _ _ fun a b ab => ?_, mem_of_time (fun a s => by simp [euclid, Fin.succ_ne_zero]) fun a b ab => ?_⟩
      · have : (a.val : ℝ) < b.val := by exact_mod_cast (by omega : a.val < b.val)
        simpa using mul_lt_mul_of_pos_left this cp
      · simpa [euclid, line] using (by omega : a.val < b.val)
    refine euclidUnique n (N ∩ tube n) (oN.inter tube_open) (rot_convex.inter tube_convex) _ (W V) (dE.mono Set.inter_subset_left)
      ((dW V).mono Set.inter_subset_right) _ x0 ?_ ⟨hp, ht⟩
    filter_upwards [euclid_continuous.continuousAt.preimage_mem_nhds ((oN.inter tube_open).mem_nhds x0)] with y hy
    have oy := ordered hy.2
    rw [val y hy.1 (later_inj oy), hW V y oy]
  · -- the other order
    let σ := Equiv.swap i j
    let g : (Fin n → Fin 4 → ℂ) → ℂ := fun p => W R (p ∘ σ)
    let M : Set (Fin n → Fin 4 → ℂ) := {p | p ∘ σ ∈ tube n}
    have oM : IsOpen M := tube_open.preimage (comp_diff σ).continuous
    obtain ⟨x, x0⟩ := swappedWitness he ij sp cp
    refine euclidUnique n (N ∩ M) (oN.inter oM) (rot_convex.inter (swap_convex σ)) _ g (dE.mono Set.inter_subset_left)
      ((dW R).comp (comp_diff σ).differentiableOn fun _ h => h.2) x x0 ?_ ⟨hp, ht⟩
    filter_upwards [euclid_continuous.continuousAt.preimage_mem_nhds ((oN.inter oM).mem_nhds x0)] with y hy
    have oy : ∀ a b, a < b → (y ∘ σ) a 0 < (y ∘ σ) b 0 := ordered (x := y ∘ σ) hy.2
    have iy : Function.Injective y := by
      have := (later_inj oy).comp σ.symm.injective
      simpa [Function.comp_assoc] using this
    rw [val y hy.1 iy]
    change _ = W R (euclid (y ∘ σ))
    rw [hW _ _ oy]
    exact st y iy

end
end TargetReconstruction.Flux.Exchange
