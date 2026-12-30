import Shell.Setting
import WardLib.Turn

/-! # The coefficient of `φφ` is asymptotically invariant under rotations

The pair `φφ` with radial profiles and all words are invariant under rotations. So the expansion in the word `l` at `z` and the expansion in the
rotated word at the rotated point have the same left side. -/

noncomputable section

open scoped SchwartzMap Topology
open MeasureTheory Filter Metric SchwartzKernel
open GoT (Test Theory E4 SL2 M2 euc)
open LatticeGap.Xi (Word tests partialT Scaled SepA SepP Rules EuclideanVacuum)
open LatticeDag.Xi (Small Radial PhiExpansion)

namespace Shell

variable {T : Theory} {ω : Word T.L → ℂ} {ch : Module.End ℂ T.L} {r : ℕ → ℝ} {χ₁ χ₂ ψ : Test} {h₁ h₂ e : ℕ → E4 → Test} {D : ℕ → T.L}

/-- `x ↦ f (R x)`. -/
def turn (R : E4 ≃ₗᵢ[ℝ] E4) (f : Test) : Test := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ R.toContinuousLinearEquiv f

theorem turn_apply (R : E4 ≃ₗᵢ[ℝ] E4) (f : Test) (x : E4) : turn R f x = f (R x) := rfl

theorem tsupport_turn (R : E4 ≃ₗᵢ[ℝ] E4) (f : Test) : tsupport (turn R f) = R ⁻¹' tsupport f :=
  (R.toHomeomorph.preimage_closure (Function.support f)).symm

theorem sepA_turn (R : E4 ≃ₗᵢ[ℝ] E4) {l : List Test} (h : SepA l) : SepA (l.map (turn R)) := by
  refine ⟨fun f hf => ?_, ?_⟩
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
    exact (h.1 g hg).comp_homeomorph R.toHomeomorph
  · rw [List.pairwise_map]
    refine h.2.imp fun {f g} hfg => ?_
    rw [tsupport_turn, tsupport_turn]
    exact hfg.preimage _

/-- A radial profile at `z₀` turns into the profile at `R z₀`. -/
theorem scaled_turn (R : E4 ≃ₗᵢ[ℝ] E4) {χ h h' : Test} (rad : Radial χ) {ρ : ℝ} {z₀ : E4} (e : Scaled ρ z₀ χ h) (e' : Scaled ρ (R z₀) χ h') (x : E4) :
    h' (R x) = h x := by
  rw [e, e']
  congr 1
  refine rad _ _ ?_
  rw [norm_smul, norm_smul, ← map_sub, R.norm_map]

theorem rotate_word (v : EuclideanVacuum T ω ch) {A B : SL2} (uA : A.1 ∈ unitary M2) (uB : B.1 ∈ unitary M2) {R : E4 ≃ₗᵢ[ℝ] E4}
    (hR : ∀ w, euc (R w) = A.1 * euc w * B.1.transpose) {l l' : Word T.L}
    (h : List.Forall₂ (fun p q => q.1 = T.rot (A, B) p.1 ∧ ∀ x, q.2 (R x) = p.2 x) l l') (hs : SepA (tests l)) : ω l' = ω l :=
  v.rotate A B uA uB l l' (h.imp fun p q a => ⟨a.1, fun x x' e => by
    rw [← hR] at e
    rw [LatticeDag.Xi.euc_inj e]; exact a.2 x⟩) hs

theorem Shells.rot_van (S : Shells T ω ch r χ₁ χ₂ ψ h₁ h₂ e D) {A B : SL2} (uA : A.1 ∈ unitary M2) (uB : B.1 ∈ unitary M2) :
    Van ω e fun j => T.rot (A, B) (D j) - D j := by
  intro l' K hK hl hd
  obtain ⟨R, hR⟩ := GoT.WardProof.Turn.isom (A, B) uA uB
  let l : Word T.L := l'.map fun p => (T.rot (A, B)⁻¹ p.1, turn R p.2)
  have tl : tests l = (tests l').map (turn R) := by simp [l, tests, Function.comp_def]
  have sl : SepA (tests l) := tl ▸ sepA_turn R hl
  have back : List.Forall₂ (fun p q => q.1 = T.rot (A, B) p.1 ∧ ∀ x, q.2 (R x) = p.2 x) l l' := by
    rw [List.forall₂_map_left_iff]
    refine List.forall₂_same.2 fun p _ => ⟨?_, fun x => rfl⟩
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]; rfl
  have φφ := fun g => (S.lab.multiplet.φ_scalar g).1
  have hK' : IsCompact (R ⁻¹' K) := R.toHomeomorph.isCompact_preimage.2 hK
  have hd' : ∀ f ∈ tests l, Disjoint (R ⁻¹' K) (tsupport f) := by
    rw [tl]
    intro f hf
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
    rw [tsupport_turn]; exact (hd g hg).preimage _
  have E1 := S.err l' K hK hl hd
  have E2 : Fade (fun j z => Err ω h₁ h₂ e D l j (R.symm z)) K := fun ε hε =>
    (S.err l _ hK' sl hd' ε hε).mono fun j hj z hz => hj _ (by simpa using hz)
  refine (E1.sub E2).congr ?_
  filter_upwards [S.beside hl hK hd, S.beside sl hK' hd', S.beside₂ sl hK' hd'] with j a1 a2 a3 z hz
  obtain ⟨z₀, rfl⟩ := R.surjective z
  have hz' : z₀ ∈ R ⁻¹' K := hz
  rw [R.symm_apply_apply]
  have w0 : ω l' = ω l := rotate_word S.vac uA uB hR back sl
  have t1 := scaled_turn R S.rad₁ (S.s₁ j z₀) (S.s₁ j (R z₀))
  have t2 := scaled_turn R S.rad₂ (S.s₂ j z₀) (S.s₂ j (R z₀))
  have t3 := scaled_turn R S.rad (S.s j z₀) (S.s j (R z₀))
  have w1 : ω ((T.φ, h₁ j (R z₀)) :: (T.φ, h₂ j (R z₀)) :: l') = ω ((T.φ, h₁ j z₀) :: (T.φ, h₂ j z₀) :: l) :=
    rotate_word S.vac uA uB hR (.cons ⟨(φφ _).symm, t1⟩ (.cons ⟨(φφ _).symm, t2⟩ back)) (a3 z₀ hz')
  have w2 : ω [(T.φ, h₁ j (R z₀)), (T.φ, h₂ j (R z₀))] = ω [(T.φ, h₁ j z₀), (T.φ, h₂ j z₀)] :=
    rotate_word S.vac uA uB hR (.cons ⟨(φφ _).symm, t1⟩ (.cons ⟨(φφ _).symm, t2⟩ .nil)) (S.two j z₀)
  have w3 : ω ((T.rot (A, B) (D j), e j (R z₀)) :: l') = ω ((D j, e j z₀) :: l) :=
    rotate_word S.vac uA uB hR (.cons ⟨rfl, t3⟩ back) (a2 z₀ hz')
  have w4 := (first_linear (sepA_eq ▸ S.vac.rules) (l := l') (f := e j (R z₀)) (sepA_iff.1 (a1 _ hz))).map_sub (T.rot (A, B) (D j)) (D j)
  simp only [Err]
  rw [w0, w1, w2, w4, w3]
  ring

end Shell
