import Recon.Compose.Points
import Recon.Stmt.Lorentz

/-! # `CovariantCyclic` from its nodes -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology

open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors LatticeDag.FieldNodes

namespace Recon

variable {Label : Type} [AddCommGroup Label] [Module ℂ Label]

/-- A closed subspace that contains the vectors at complex points is everything. -/
theorem points_total {S : Schwinger Label} {o : Ops Label} (K : Space S o) {U : PoincareRep K.H} {A : ∀ k, (Fin k → Label) → (Fin k → Fin 4 → ℂ) → U.smooth}
    (av : ∀ k (V : Fin k → Label), IsAverage K A V) (M : Submodule ℂ K.H) (h : ∀ k V, ∀ z ∈ tubeP k, (A k V z : K.H) ∈ M) : Dense (M : Set K.H) := by
  have words (F : Wd Label) (pF : Positive F) : K.cls F ∈ M.topologicalClosure := by
    obtain ⟨k, V, f, rfl⟩ : ∃ (k : ℕ) (V : Fin k → Label) (f : Fin k → Test), F = word V f :=
      ⟨F.length, fun j => (F.get j).1, fun j => (F.get j).2, by simp [word]⟩
    rw [av k V f pF, ← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
    intro y hy
    by_cases i : Integrable fun x : Fin k → E4 => (∏ j, f j (x j)) • (A k V (euclid x) : K.H)
    swap
    · rw [integral_undef i, inner_zero_right]
    rw [← integral_inner i]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
    simp only [Pi.zero_apply, inner_smul_right]
    by_cases s : ∀ j, x j ∈ tsupport (f j)
    · have m : x ∈ later k := by
        have q := pF.1.2
        rw [word, List.pairwise_ofFn] at q
        exact ⟨fun i j ij => q ij _ (s i) _ (s j), fun j => pF.2 (V j, f j) (by rw [word, List.mem_ofFn]; exact ⟨j, rfl⟩) _ (s j)⟩
      rw [Submodule.inner_left_of_mem_orthogonal (h k V _ (euclid_memP m)) hy, mul_zero]
    · push Not at s
      obtain ⟨j, hj⟩ := s
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (image_eq_zero_of_notMem_tsupport (f := f j) hj), zero_mul]
  have le : Submodule.span ℂ (K.cls '' {F | Positive F}) ≤ M.topologicalClosure :=
    Submodule.span_le.mpr fun v hv => by obtain ⟨F, pF, rfl⟩ := hv; exact words F pF
  have d : Dense (M.topologicalClosure : Set K.H) := K.dense.mono le
  rw [Submodule.topologicalClosure_coe] at d
  exact dense_closure.mp d

theorem covariantCyclic_of_nodes (hκ : ∃ κ, IsHeat κ) (hP : PointVectors) (hV : VacuumFixed Label) (hE : EnergyPositive Label) (hC : ConeOfHalf) (hO : OneField Label)
    (hG : Generated) (hT : TubeLorentz) (hS : SpinPoints Label) (hB : BoostPoints Label) (hF : FieldMoves) : CovariantCyclic Label := by
  intro S G o ax K U Ω φ a q l
  obtain ⟨κ, hκ⟩ := hκ
  have c := core_of ax K hV hE hC a q l
  obtain ⟨A, hA, loc⟩ := hP _ c κ hκ
  have av := average ax K hO a q c hκ hA
  constructor
  · have d : Dense (Submodule.span ℂ {v : K.H | ∃ k V, ∃ z ∈ tubeP k, v = A k V z} : Set K.H) :=
      points_total K av _ fun k V z hz => Submodule.subset_span ⟨k, V, z, hz, rfl⟩
    have mv : ∀ B : SL2, ∀ B' : SL2, B'.1 = B.1.map conj → Moves (raw K U Ω φ) A B B' := by
      refine hG _ (fun B u B' e => hS S G o ax K U Ω φ a q c κ hκ A hA av B B' e u)
        (fun k t B b B' e => hB S G o ax K U Ω φ a q c κ hκ A hA av k t B B' e b) fun B C hB hC D e => ?_
      let cj (B : SL2) : SL2 := Matrix.SpecialLinearGroup.map (starRingEnd ℂ) B
      have D' : D = cj B * cj C := by
        rw [← map_mul]; exact Subtype.ext e
      intro k V z hz
      have h1 := hC (cj C) rfl k V z hz
      have h2 := hB (cj B) rfl k (fun j => o.rot (C, cj C) (V j)) (clor C z) (hT.1 C k z hz)
      change U.lor (B * C) (A k V z) = (A k (fun j => o.rot (B * C, D) (V j)) (clor (B * C) z) : K.H)
      change U.lor C (A k V z) = _ at h1
      change U.lor B _ = (A k (fun j => o.rot (B, cj B) (o.rot (C, cj C) (V j))) _ : K.H) at h2
      have r (V : Label) : o.rot (B * C, D) V = o.rot (B, cj B) (o.rot (C, cj C) V) := by
        rw [D', show (B * C, cj B * cj C) = (B, cj B) * (C, cj C) from rfl, map_mul]; rfl
      simp only [r, hT.2]
      rw [← h2, map_mul]
      exact congrArg (U.lor B) h1
    exact fun V B B' h h' e hh v => hF _ c κ hκ A hA d B B' e (mv B B' e) V h h' hh v
  · let M : Submodule ℂ K.H := ((raw K U Ω φ).localVectors.map U.smooth.subtype).topologicalClosure
    have d := points_total K av M fun k V z hz => by
      have := loc k V z hz
      change _ ∈ closure _
      simpa using this
    change Dense (U.smooth.subtype '' _)
    change Dense (closure _) at d
    simpa using dense_closure.mp d

end Recon
