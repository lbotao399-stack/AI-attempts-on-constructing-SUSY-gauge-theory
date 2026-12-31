import TargetReconstruction.VacuumSectors.Nodes
import Recon.Compose.Tube
import Recon.Proof.InsertionTools
import Recon.Proof.ProductFunction

namespace TargetReconstruction.Donor
open MeasureTheory Filter Complex Paper GoT LatticeGap LatticeDag.Sectors
open scoped Topology ContDiff SchwartzMap InnerProductSpace
noncomputable section

variable {k : ℕ}

/-- The change of coordinates sends the paper's tube into the donor tube. -/
private theorem sector_tube {z : Fin k → Fin 4 → ℂ} (hz : z ∈ Paper.tube k) :
    (fun j => toOldC (z j)) ∈ LatticeGap.tube k := by
  intro i j ij
  obtain ⟨ht, hs⟩ := hz i j (Fin.lt_def.mpr (by omega))
  simp [lorentzForm, metric, Fin.sum_univ_four] at hs
  simp [toOldC, Fin.sum_univ_three]
  constructor
  · simp only [sub_im] at ht
    linarith
  · linarith

/-- The tube kernel is continuous in the paper's coordinates. -/
private theorem sector_kernel_continuous {R : (Fin k → Fin 4 → ℂ) → 𝓢(Fin k → E4, ℂ)}
    (hR : IsTubeKernel k R) :
    ContinuousOn (fun z => R (fun j => toOldC (z j))) (Paper.tube k) := by
  have hc : Continuous (fun (z : Fin k → Fin 4 → ℂ) j => toOldC (z j)) := by
    refine continuous_pi fun j => continuous_pi fun μ => ?_
    fin_cases μ <;> simp [toOldC] <;> fun_prop
  exact hR.continuousOn.comp hc.continuousOn fun _ hz => sector_tube hz

variable {T : GoT.Theory} {C : Central T} {F : C.Λ → Sector T} {good : Set C.Λ}
  {Φ : ∀ (a : C.Λ) (k : ℕ), (Fin k → T.L) → 𝓢(Fin k → E4, ℂ) →L[ℂ] (F a).H}
  {R : ∀ k, (Fin k → Fin 4 → ℂ) → 𝓢(Fin k → E4, ℂ)}

/-- Uniqueness of the continuation identifies the average with the original function. -/
private theorem sector_average (hT : Recon.Core T) (hF : Fields T) (G : GoodSectors C F good Φ)
    (hR : IsTubeKernel k (R k)) (v : Fin k → T.L) {W : (Fin k → Fin 4 → ℂ) → ℂ}
    (hW : LatticeGap.Continues T v W) {z : Fin k → Fin 4 → ℂ} (hz : z ∈ Paper.tube k) :
    Integrable (fun a => (sectorTheory F Φ R a).continued v z) C.μ ∧
      ∫ a, (sectorTheory F Φ R a).continued v z ∂C.μ = W (fun j => toOldC (z j)) := by
  obtain ⟨Ψ, hΨ⟩ := Recon.Ins.exists_smearing hT.laws v
  have eq := continues_unique (hR.continues T hF hT.spectrum v Ψ hΨ) hW (sector_tube hz)
  obtain ⟨hi, he⟩ := G.value k v Ψ hΨ (R k (fun j => toOldC (z j)))
  have hu := he Set.univ MeasurableSet.univ
  rw [setIntegral_univ, C.univ] at hu
  exact ⟨hi, hu.trans eq⟩

/-- The uniform smearing estimate has a common upper bound on each compact subset of the tube. -/
private theorem sector_bounded (G : GoodSectors C F good Φ) (hR : IsTubeKernel k (R k))
    (v : Fin k → T.L) (K : Set (Fin k → Fin 4 → ℂ)) (hc : IsCompact K) (hk : K ⊆ Paper.tube k) :
    ∃ b : ℝ, ∀ a ∈ good, ∀ z ∈ K, ‖(sectorTheory F Φ R a).continued v z‖ ≤ b := by
  obtain ⟨c, s, hs⟩ := G.bound k v
  let q := s.sup (schwartzSeminormFamily ℂ (Fin k → E4) ℂ)
  have hq : Continuous q := Seminorm.continuous_finsetSup fun i _ =>
    (schwartz_withSeminorms ℂ (Fin k → E4) ℂ).continuous_seminorm i
  have hb : ContinuousOn (fun z => c * q (R k (fun j => toOldC (z j)))) K :=
    continuousOn_const.mul (hq.comp_continuousOn ((sector_kernel_continuous hR).mono hk))
  obtain ⟨b, h⟩ := hc.bddAbove_image hb
  refine ⟨b, fun a ha z hz => ?_⟩
  let P := R k (fun j => toOldC (z j))
  have hn : ‖((F a).Ω : (F a).H)‖ = 1 := (G.pure a ha).fields.vacuum_norm
  have hi := norm_inner_le_norm (𝕜 := ℂ) ((F a).Ω : (F a).H) (Φ a k v P)
  rw [hn, one_mul] at hi
  exact hi.trans ((hs a ha P).trans (h ⟨z, hz, rfl⟩))

/-- A product of donor fields acts on the vacuum as the corresponding target word. -/
private theorem sector_product (T : GoT.Theory)
    (W : ∀ n : ℕ, (Fin n → T.L) → (Fin n → Fin 4 → ℂ) → ℂ)
    (p : Fin k → T.L × TargetReconstruction.Test) :
    (List.ofFn fun j => T.field (p j).1 (pull (p j).2)).prod T.Ω =
      (new T.U T.Ω T.field W).word (List.ofFn p) T.Ω := by
  induction k with
  | zero => simp [Theory.word]
  | succ k ih =>
    simp only [List.ofFn_succ, List.prod_cons, Module.End.mul_apply, Theory.word, List.foldr_cons]
    exact congrArg (T.field (p 0).1 (pull (p 0).2)) (ih (fun j => p j.succ))

/-- Smearing the product of pulled test functions produces the target word vector. -/
private theorem sector_smear_word (T : GoT.Theory)
    (W : ∀ n : ℕ, (Fin n → T.L) → (Fin n → Fin 4 → ℂ) → ℂ)
    (p : Fin k → T.L × TargetReconstruction.Test) (P : 𝓢(Fin k → E4, ℂ))
    (hP : ∀ x, P x = ∏ j, pull (p j).2 (x j)) {Ψ : 𝓢(Fin k → E4, ℂ) →L[ℂ] T.H}
    (hΨ : IsSmearing T (fun j => (p j).1) Ψ) :
    Ψ P = ((new T.U T.Ω T.field W).word (List.ofFn p) T.Ω).val :=
  (hΨ (fun j => pull (p j).2) P hP).trans (congrArg Subtype.val (sector_product T W p))

/-- Integrating word expectations over a measurable set pairs the word with its projected vacuum. -/
private theorem sector_part (hT : Recon.Core T) (G : GoodSectors C F good Φ)
    (R : ∀ n, (Fin n → Fin 4 → ℂ) → 𝓢(Fin n → E4, ℂ))
    (W : ∀ n : ℕ, (Fin n → T.L) → (Fin n → Fin 4 → ℂ) → ℂ)
    {E : Set C.Λ} (hE : MeasurableSet E) (w : List (T.L × TargetReconstruction.Test)) :
    Integrable (fun a => ⟪((F a).Ω : (F a).H), ((sectorTheory F Φ R a).word w (F a).Ω).val⟫_ℂ) C.μ ∧
      ∫ a in E, ⟪((F a).Ω : (F a).H), ((sectorTheory F Φ R a).word w (F a).Ω).val⟫_ℂ ∂C.μ =
        ⟪C.R E T.Ω, ((new T.U T.Ω T.field W).word w T.Ω).val⟫_ℂ := by
  obtain ⟨n, p, rfl⟩ : ∃ (n : ℕ) (p : Fin n → T.L × TargetReconstruction.Test),
      w = List.ofFn p := ⟨_, _, (List.ofFn_get w).symm⟩
  let v := fun j => (p j).1
  obtain ⟨P, hP⟩ := Recon.productFunction n (fun j => pull (p j).2)
  obtain ⟨Ψ, hΨ⟩ := Recon.Ins.exists_smearing hT.laws v
  obtain ⟨hi, he⟩ := G.value n v Ψ hΨ P
  have hg : ∀ᵐ a ∂C.μ, a ∈ good := by rw [ae_iff]; exact G.null
  have eq : (fun a => ⟪((F a).Ω : (F a).H), Φ a n v P⟫_ℂ) =ᵐ[C.μ]
      fun a => ⟪((F a).Ω : (F a).H), ((sectorTheory F Φ R a).word (List.ofFn p) (F a).Ω).val⟫_ℂ := by
    filter_upwards [hg] with a ha
    exact congrArg (fun u : (F a).H => ⟪((F a).Ω : (F a).H), u⟫_ℂ)
      (sector_smear_word (F a).theory (fun k v z => ⟪((F a).Ω : (F a).H), Φ a k v (R k z)⟫_ℂ)
        p P hP (G.smearing a ha n v))
  refine ⟨hi.congr eq, (integral_congr_ae (ae_restrict_of_ae eq.symm)).trans ((he E hE).trans ?_)⟩
  rw [C.symm E hE, sector_smear_word T W p P hP hΨ]

/-- The sector functions and vacuum words satisfy the three decomposition clauses in target coordinates. -/
theorem sectorCoordinates : SectorCoordinates := by
  intro V _ _ o d H _ _ _ U Ω φ W old R hR C F good Φ G
  have hF : Fields (leveled o d U Ω φ) := { old.fields with }
  have hT := Recon.Core.of_fields hF old.spectrum
  refine ⟨?_, ?_, fun E hE => ⟨C.res hE Ω, ?_, ?_, sector_part hT G R W hE⟩⟩
  · intro k v z hz
    exact sector_average hT hF G (R := R) (hR k) v (old.continues k v) hz
  · intro k v K hc hk
    exact sector_bounded G (R := R) (hR k) v K hc hk
  · intro a
    change U.trans (toOld a) (U.lor 1 (C.R E Ω)) = C.R E Ω
    rw [map_one]
    exact (C.trans E hE (toOld a) Ω).symm.trans (congrArg (C.R E) (hF.vacuum_trans _))
  · rintro rfl
    exact C.univ Ω

end
end TargetReconstruction.Donor
