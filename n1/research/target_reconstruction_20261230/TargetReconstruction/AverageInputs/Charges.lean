import TargetReconstruction.AverageInputs.Vacuum

/-! # The charges of the sectors for the data of `AverageInputs`

The proofs are those for `FluxInputs`; the field `interaction` is not used there. -/

namespace TargetReconstruction.Average
open Matrix Complex MeasureTheory Filter Paper Flux
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

/-- The number in the flux is zero, so the laws of the flux are those of `FluxInputs`. -/
theorem fluxLaws (X : AverageInputs) : FluxLaws X.o X.G X.j X.δ X.z X.y :=
  upperVacuum X.V X.o X.o' X.G X.j X.d X.δ _ X.z X.y X.w X.euclidean X.labels X.laws X.flux

/-- The Ward identity of the average, and the limits of the currents in almost every sector. -/
theorem wardAll (X : AverageInputs) : WardLaws X.o X.G X.δ ∧
    ∀ (T : Theory X.V) (hT : Wightman X.o T), Regular T → Continues T X.G →
      ∀ (S : Type) [MeasurableSpace S] (P : Measure S) (F : S → Theory X.V), Decomposes X.o T hT P F →
        ∀ᵐ s ∂P, ∀ α, SectorAll X.o (F s) (X.j (current X.z X.y 3 (Fin.castAdd 2 α))) (X.δ α) := by
  have fx := fluxLaws X
  have odd μ α := oddNode X.V X.o X.o' X.j X.z X.y X.labels μ α
  have con α : Conserved X.G fun μ => X.j (current X.z X.y μ (Fin.castAdd 2 α)) := conserved_of X.laws.derivative (X.laws.conserved _)
  have bump α : Bump X.o X.G (fun μ => X.j (current X.z X.y μ (Fin.castAdd 2 α))) (X.δ α) :=
    bumpNode X.V X.o X.G X.euclidean _ _ (con α) fun k u x hx i => fx.flux α k u x hx i
  have rot := rotationNode X.V X.o X.o' X.G X.j X.δ X.z X.y X.euclidean X.labels bump
  have com (T : Theory X.V) (W : Wightman X.o T) (R : Regular T) (C : Continues T X.G) α : Commutes X.o T (X.j (current X.z X.y 3 (Fin.castAdd 2 α))) (X.δ α) :=
    (commuteNode_of (jumpNode_of exchangeNode) smearNode) X.V X.o X.G X.euclidean T W R C _ _ (fun μ => (odd μ _).1) (con α) (bump α)
  have num (T : Theory X.V) (C : Continues T X.G) α : number T (X.δ α (X.o.star (X.j (current X.z X.y 3 (Fin.castAdd 2 α))))) = 0 := by
    have e := C 1 (fun _ => X.δ α (X.o.star (X.j (current X.z X.y 3 (Fin.castAdd 2 α))))) 0 fun i j ij => absurd ij (by omega)
    rw [fx.vacuum α] at e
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
    obtain ⟨T, W, R, C, N⟩ := reconstruction X.V X.o X.G X.euclidean
    refine backNode X.V X.o X.G X.euclidean T W C (X.δ α) (sg α) ((vanishesNode_of adjointCommuteNode adjointNumberNode (normNode_of latticeNode) meanOddNode) X.V X.o T W R _ _ (odd _ _).1 (fun v f => ?_) (com T W R C α) (num T C α)) k u y hy
    have e := N _ (sg α v) f
    have l : T.field (X.o.par (X.δ α v) + X.δ α (X.o.par v)) f = T.field (X.o.par (X.δ α v)) f + T.field (X.δ α (X.o.par v)) f := by
      ext ψ
      simpa using congrArg Subtype.val (W.linear_label 1 (X.o.par (X.δ α v)) (X.δ α (X.o.par v)) f ψ)
    exact eq_neg_of_add_eq_zero_left (l ▸ e)
  · intro T W R C S _ P F dec
    rw [ae_all_iff]
    intro α
    have a := sectorCommuteNode X.V X.o T W X.countable S P F dec _ _ (com T W R C α)
    filter_upwards [a, number_sector (positiveNode_of latticeNode) dec (odd _ _).1 a (num T C α)] with s b n
    exact sectorAll_of adjointCommuteNode adjointNumberNode insideNode (chargeNode_of adjointCommuteNode (normNode_of latticeNode) meanOddNode) (dec.wightman s) (dec.regular s) (odd _ _).1 (odd _ _).2 b n

/-- The integrals of the currents converge in almost every sector, and the varied words lie in the space of the target fields. -/
theorem currents (X : AverageInputs) (T : Theory X.V) (hT : Wightman X.o T) (rT : Regular T) (hc : Continues T X.G)
    (S : Type) [MeasurableSpace S] (P : Measure S) (F : S → Theory X.V) (dec : Decomposes X.o T hT P F) :
    ∀ᵐ s ∂P, SectorCurrents X.o (F s) X.j X.δ X.z X.y := by
  filter_upwards [wardAll X |>.2 T hT rT hc S P F dec] with s c
  refine ⟨fun α h hh Ω hΩ ψ hψ w _ => (c α).charge h hh Ω hΩ ψ (words_mono _ (Set.subset_univ _) hψ) w, fun α Ω hΩ w hw t ht => ?_⟩
  have i := (c α).inside (LinearMap.range X.j) ⟨_, rfl⟩ ⟨_, X.labels.star _⟩ (by rintro _ ⟨v, rfl⟩; exact ⟨_, X.labels.rot _ v⟩) Ω hΩ w (by simpa using hw) t ht
  rw [LinearMap.coe_range] at i
  exact i

/-- In almost every sector there are charges. -/
theorem charges (X : AverageInputs) (T : Theory X.V) (hT : Wightman X.o T) (rT : Regular T) (hc : Continues T X.G)
    (hn : ∀ v, IsNull X.G v → ∀ f, T.field v f = 0) (S : Type) [MeasurableSpace S] (P : Measure S) (F : S → Theory X.V) (dec : Decomposes X.o T hT P F) :
    ∀ᵐ s ∂P, ∃ Q Qstar : Fin 2 → (F s).domain →ₗ[ℂ] (F s).H, Charges X.o (F s) X.j X.δ (fun α => X.o.adjointVariation (X.δ α)) X.z X.y Q Qstar := by
  have w := (wardAll X).1
  filter_upwards [sectorWard X.V X.o T hT rT X.countable S P F dec X.δ (fun α => Ward.realWardNode X.V X.o X.G T hT hc (X.δ α) (w.ward α)) (Ward.realRotationNode X.V X.o X.G T hT hn X.δ w),
    currents X T hT rT hc S P F dec] with s h1 h2
  obtain ⟨Q, Qstar, h4, h5⟩ := h1
  exact ⟨Q, Qstar, Ward.charges_of h4 h5 h2⟩

end
end TargetReconstruction.Average
