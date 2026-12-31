import TargetReconstruction.FluxInputs.Nodes

/-! # `WardFromFlux` from its nodes -/

namespace TargetReconstruction.Flux
open Matrix Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem conserved_of {G : Points V} {d : Fin 4 → V →ₗ[ℂ] V} {J : Fin 4 → V}
    (hd : ∀ μ v k (i : Fin k) (u : Fin k → V) x, Function.Injective x →
      HasDerivAt (fun t : ℝ => G k (Function.update x i (x i + t • EuclideanSpace.single μ 1)) (Function.update u i v)) (G k x (Function.update u i (d μ v))) 0)
    (h : IsNull G (∑ μ, (if μ = 3 then I else 1 : ℂ) • d μ (J μ))) : Conserved G J := by
  intro k i u x hx
  have e := h k i u x hx
  rw [MultilinearMap.map_update_sum] at e
  rw [← e]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [(hd μ (J μ) k i u x hx).deriv, MultilinearMap.map_update_smul, smul_eq_mul]

/-- The number of the average is the mean of the numbers of the sectors. They are not negative, so they vanish. -/
theorem number_sector (hP : PositiveNode) {o : Ops V} {T : Theory V} {hT : Wightman o T} {S : Type} [MeasurableSpace S] {P : Measure S} {F : S → Theory V}
    (dec : Decomposes o T hT P F) {J : V} {D : V →ₗ[ℂ] V} (hJ : o.par J = -J) (hC : ∀ᵐ s ∂P, Commutes o (F s) J D) (h0 : number T (D (o.star J)) = 0) :
    ∀ᵐ s ∂P, number (F s) (D (o.star J)) = 0 := by
  have hz : (0 : Fin 1 → Fin 4 → ℂ) ∈ tube 1 := fun i j ij => absurd ij (by omega)
  obtain ⟨hi, hm⟩ := dec.average (fun _ : Fin 1 => D (o.star J)) 0 hz
  have pos : ∀ᵐ s ∂P, (number (F s) (D (o.star J))).im = 0 ∧ 0 ≤ (number (F s) (D (o.star J))).re := by
    filter_upwards [hC] with s hs
    exact hP V o (F s) (dec.wightman s) (dec.regular s) J D hJ hs
  have hr : ∫ s, (number (F s) (D (o.star J))).re ∂P = 0 := by
    have := (reCLM.integral_comp_comm hi)
    simp only [reCLM_apply] at this
    change ∫ s, ((F s).continued _ 0).re ∂P = 0
    rw [this, hm]
    exact congrArg re h0
  have hz := (integral_eq_zero_iff_of_nonneg_ae (pos.mono fun s h => h.2) hi.re).1 hr
  filter_upwards [hz, pos] with s h1 h2
  exact Complex.ext h1 h2.1

/-- What the flux gives in one sector, for all labels. -/
structure SectorAll (o : Ops V) (T : Theory V) (J : V) (D : V →ₗ[ℂ] V) : Prop where
  /-- The integrals of the current converge to the variation, beside words in all labels. -/
  charge : ∀ h, IsChargeSequence h → ∀ Ω : T.domain, (Ω:T.H) = T.vacuum → ∀ ψ ∈ T.words Set.univ, ∀ w : List (V × Test),
    Tendsto (fun R => ⟪(ψ:T.H), T.field J (h R) (T.word w Ω)⟫_ℂ) atTop (𝓝 ⟪(ψ:T.H), T.vary o D w Ω⟫_ℂ)
  /-- The same for the adjoint current. -/
  charge_star : ∀ h, IsChargeSequence h → ∀ Ω : T.domain, (Ω:T.H) = T.vacuum → ∀ ψ ∈ T.words Set.univ, ∀ w : List (V × Test),
    Tendsto (fun R => ⟪(ψ:T.H), T.field (o.star J) (h R) (T.word w Ω)⟫_ℂ) atTop (𝓝 ⟪(ψ:T.H), T.vary o (o.adjointVariation D) w Ω⟫_ℂ)
  inside : ∀ M : Submodule ℂ V, J ∈ M → o.star J ∈ M → (∀ v ∈ M, o.par v ∈ M) → ∀ Ω : T.domain, (Ω:T.H) = T.vacuum → ∀ w : List (V × Test), (∀ e ∈ w, e.1 ∈ M) → ∀ s > 0,
    (∃ χ ∈ T.words (M : Set V), ‖(T.vary o D w Ω : T.H) - χ‖ < s) ∧ ∃ χ ∈ T.words (M : Set V), ‖(T.vary o (o.adjointVariation D) w Ω : T.H) - χ‖ < s

theorem sectorAll_of (hA : AdjointCommuteNode) (hN : AdjointNumberNode) (hI : InsideNode) (hQ : ChargeNode) {o : Ops V} {T : Theory V} (W : Wightman o T) (R : Regular T) {J : V}
    {D : V →ₗ[ℂ] V} (hJ : o.par J = -J) (hJ' : o.par (o.star J) = -o.star J) (hC : Commutes o T J D) (h0 : number T (D (o.star J)) = 0) : SectorAll o T J D where
  charge := hQ V o T W R J D hJ hC h0
  charge_star := hQ V o T W R _ _ hJ' (hA V o T W J D hC) (by rw [hN V o T W J D hJ hC, h0, map_zero])
  inside M m m' hM Ω hΩ w hw s hs := ⟨hI V o T W R J D hC M m hM Ω hΩ w hw s hs, hI V o T W R _ _ (hA V o T W J D hC) M m' hM Ω hΩ w hw s hs⟩

omit [AddCommGroup V] [Module ℂ V] in
theorem words_mono (T : Theory V) {M N : Set V} (h : M ⊆ N) : T.words M ≤ T.words N :=
  Submodule.span_mono fun _ ⟨w, Ω, h1, h2, h3⟩ => ⟨w, Ω, h1, fun e he => h (h2 e he), h3⟩

/-- The result for all labels of `V`. -/
def FluxInputs.All (X : FluxInputs) : Prop :=
  ∀ (T : Theory X.V) (hT : Wightman X.o T), Regular T → Continues T X.G →
    ∀ (S : Type) [MeasurableSpace S] (P : Measure S) (F : S → Theory X.V), Decomposes X.o T hT P F →
      ∀ᵐ s ∂P, ∀ α, SectorAll X.o (F s) (X.j (current X.z X.y 3 (Fin.castAdd 2 α))) (X.δ α)

theorem wardFromFlux_all (hR : Reconstruction) (h1 : BumpNode) (h2 : RotationNode) (h3 : OddNode) (h4 : CommuteNode) (h5 : AdjointCommuteNode) (h6 : SectorCommuteNode)
    (h7 : PositiveNode) (h8 : VanishesNode) (h9 : BackNode) (h10 : InsideNode) (h11 : ChargeNode) (h12 : AdjointNumberNode) (X : FluxInputs) :
    WardLaws X.o X.G X.δ ∧ FluxInputs.All X := by
  have odd μ α := h3 X.V X.o X.o' X.j X.z X.y X.labels μ α
  have con α : Conserved X.G fun μ => X.j (current X.z X.y μ (Fin.castAdd 2 α)) := conserved_of X.laws.derivative (X.laws.conserved _)
  have bump α : Bump X.o X.G (fun μ => X.j (current X.z X.y μ (Fin.castAdd 2 α))) (X.δ α) :=
    h1 X.V X.o X.G X.euclidean _ _ (con α) fun k u x hx i => X.flux.flux α k u x hx i
  have rot := h2 X.V X.o X.o' X.G X.j X.δ X.z X.y X.euclidean X.labels bump
  have com (T : Theory X.V) (W : Wightman X.o T) (R : Regular T) (C : Continues T X.G) α : Commutes X.o T (X.j (current X.z X.y 3 (Fin.castAdd 2 α))) (X.δ α) :=
    h4 X.V X.o X.G X.euclidean T W R C _ _ (fun μ => (odd μ _).1) (con α) (bump α)
  have num (T : Theory X.V) (C : Continues T X.G) α : number T (X.δ α (X.o.star (X.j (current X.z X.y 3 (Fin.castAdd 2 α))))) = 0 := by
    have e := C 1 (fun _ => X.δ α (X.o.star (X.j (current X.z X.y 3 (Fin.castAdd 2 α))))) 0 fun i j ij => absurd ij (by omega)
    rw [X.flux.vacuum α] at e
    rw [← e, number]
    congr 1
    funext i μ
    simp [euclidean]
  have sg α v : IsNull X.G (X.o.par (X.δ α v) + X.δ α (X.o.par v)) := by
    have u : (-1 : SL2).val ∈ unitaryGroup (Fin 2) ℂ := by simp [mem_unitaryGroup_iff]
    have e := rot (-1) (-1) u u α v
    have i : ((-1 : SL2)⁻¹).val = -1 := by rw [inv_neg, inv_one]; simp
    rw [i] at e
    fin_cases α <;> simpa [Fin.sum_univ_two, Ops.par, sub_eq_add_neg] using e
  constructor
  · refine ⟨fun α k u y hy => ?_, rot⟩
    obtain ⟨T, W, R, C, N⟩ := hR X.V X.o X.G X.euclidean
    refine h9 X.V X.o X.G X.euclidean T W C (X.δ α) (sg α) (h8 X.V X.o T W R _ _ (odd _ _).1 (fun v f => ?_) (com T W R C α) (num T C α)) k u y hy
    have e := N _ (sg α v) f
    have l : T.field (X.o.par (X.δ α v) + X.δ α (X.o.par v)) f = T.field (X.o.par (X.δ α v)) f + T.field (X.δ α (X.o.par v)) f := by
      ext ψ
      simpa using congrArg Subtype.val (W.linear_label 1 (X.o.par (X.δ α v)) (X.δ α (X.o.par v)) f ψ)
    exact eq_neg_of_add_eq_zero_left (l ▸ e)
  · intro T W R C S _ P F dec
    rw [ae_all_iff]
    intro α
    have a := h6 X.V X.o T W X.countable S P F dec _ _ (com T W R C α)
    filter_upwards [a, number_sector h7 dec (odd _ _).1 a (num T C α)] with s b n
    exact sectorAll_of h5 h12 h10 h11 (dec.wightman s) (dec.regular s) (odd _ _).1 (odd _ _).2 b n

theorem wardFromFlux_of (hR : Reconstruction) (h1 : BumpNode) (h2 : RotationNode) (h3 : OddNode) (h4 : CommuteNode) (h5 : AdjointCommuteNode) (h6 : SectorCommuteNode)
    (h7 : PositiveNode) (h8 : VanishesNode) (h9 : BackNode) (h10 : InsideNode) (h11 : ChargeNode) (h12 : AdjointNumberNode) : WardFromFlux := by
  intro X
  obtain ⟨a, b⟩ := wardFromFlux_all hR h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 X
  refine ⟨a, fun T W R C _ S _ P F dec => ?_⟩
  filter_upwards [b T W R C S P F dec] with s c
  refine ⟨fun α h hh Ω hΩ ψ hψ w _ => (c α).charge h hh Ω hΩ ψ (words_mono _ (Set.subset_univ _) hψ) w, fun α Ω hΩ w hw t ht => ?_⟩
  have i := (c α).inside (LinearMap.range X.j) ⟨_, rfl⟩ ⟨_, X.labels.star _⟩ (by rintro _ ⟨v, rfl⟩; exact ⟨_, X.labels.rot _ v⟩) Ω hΩ w (by simpa using hw) t ht
  rw [LinearMap.coe_range] at i
  exact i

end
end TargetReconstruction.Flux
