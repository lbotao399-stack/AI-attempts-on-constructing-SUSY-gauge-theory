import XuGap.KernelMate
import XuGap.PlusProfiles

/-!
# From local unique continuation on the kernel to two readout lines

The rank on one nonzero line is two by quaternionic reality. Select a
second line using a zero mode invisible to the first. Surjectivity of
the simultaneous readout and dimension four give injectivity.
-/

noncomputable section
open Matrix Module
namespace XuGap

variable {n : ℕ} [NeZero n] {D : CBlock (FullSlot n)}

theorem chargedOverlap.line_span (h : chargedOverlap D)
    {p : MajoranaPairs n} {v : FullSlot n → ℂ} (hd : D *ᵥ v = 0)
    (hp : pairRead p v ≠ 0) (w : Fin 2 → ℂ) :
    ∃ u, D *ᵥ u = 0 ∧ pairRead p u = w ∧
      ∀ q, pairRead q v = 0 → pairRead q u = 0 := by
  obtain ⟨a,b,hab⟩ := line_interpolate hp w
  refine ⟨a • v + b • kernelMate v,?_,hab,?_⟩
  · rw [mulVec_add, mulVec_smul, mulVec_smul, hd, h.mate_zero hd, smul_zero, smul_zero, zero_add]
  · intro q hq
    have hq' : pairRead q (kernelMate v) = 0 := by
      obtain ⟨ha,hb⟩ := mate_line q v
      rw [hq,Pi.zero_apply,map_zero] at ha
      rw [hq,Pi.zero_apply,map_zero,neg_zero] at hb
      funext i
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
      · exact ha
      · exact hb
    change a • pairRead q v + b • pairRead q (kernelMate v) = 0
    rw [hq,hq',smul_zero,smul_zero,zero_add]

theorem chargedOverlap.two_span (h : chargedOverlap D) {u v : FullSlot n → ℂ}
    {p q : MajoranaPairs n} (hu : D *ᵥ u = 0) (hv : D *ᵥ v = 0)
    (hu₁ : pairRead p u ≠ 0) (hv₁ : pairRead p v = 0) (hv₂ : pairRead q v ≠ 0)
    (w : Paired (Fin 2) → ℂ) :
    ∃ z, D *ᵥ z = 0 ∧ ∀ k, z (markedPairSlots p q k) = w k := by
  obtain ⟨a,ha,ha₁,_⟩ := h.line_span hu hu₁ (fun i => w (0,i))
  obtain ⟨b,hb,hb₂,hb'⟩ := h.line_span hv hv₂ (fun i => w (1,i) - pairRead q a i)
  have hb₁ := hb' p hv₁
  refine ⟨a+b, by rw [mulVec_add, ha, hb, add_zero],?_⟩
  rintro ⟨k,i⟩
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · change pairRead p a i + pairRead p b i = w (0,i)
    rw [ha₁, hb₁, Pi.zero_apply, add_zero]
  · change pairRead q a i + pairRead q b i = w (1,i)
    rw [hb₂]
    change pairRead q a i + (w (1,i) - pairRead q a i) = w (1,i)
    ring

theorem readsKernel_of_onto {p q : MajoranaPairs n}
    (hd : finrank ℂ (LinearMap.ker D.mulVecLin) = 4)
    (h : ∀ w : Paired (Fin 2) → ℂ, ∃ z, D *ᵥ z = 0 ∧ ∀ k, z (markedPairSlots p q k) = w k) :
    readsKernel D (markedPairSlots p q) := by
  let T : LinearMap.ker D.mulVecLin →ₗ[ℂ] (Paired (Fin 2) → ℂ) :=
    { toFun := fun v i => v.val (markedPairSlots p q i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he : finrank ℂ (LinearMap.ker D.mulVecLin) = finrank ℂ (Paired (Fin 2) → ℂ) := by
    rw [hd, finrank_pi]
    simp [Paired]
  have hs : Function.Surjective T := by
    intro w
    obtain ⟨z,hz,hh⟩ := h w
    exact ⟨⟨z,hz⟩,funext hh⟩
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr hs
  refine ⟨?_,h⟩
  intro v hv hz
  have h₀ : T ⟨v,hv⟩ = 0 := funext hz
  exact congrArg Subtype.val (hi (h₀.trans (map_zero T).symm))

def profileSees (D : CBlock (FullSlot n)) (f : BoxSite n → ℝ) : Prop :=
  ∀ v, D *ᵥ v = 0 → v ≠ 0 → ∃ x a, 0 < f x ∧ pairRead (plusLabel x a) v ≠ 0

theorem chargedOverlap.markedKernel_of_profiles (h : chargedOverlap D)
    {f g : BoxSite n → ℝ} (hd : finrank ℂ (LinearMap.ker D.mulVecLin) = 4)
    (hf : profileSees D f) (hg : profileSees D g) : markedKernel D f g := by
  obtain ⟨u,hun,hu,_⟩ := oneBit_misses D 0 (by omega)
  obtain ⟨x,a,hx,h₁⟩ := hf u hu hun
  obtain ⟨v,hvn,hv,hv₁⟩ := oneBit_misses D (plusLabel x a) (by omega)
  obtain ⟨y,b,hy,h₂⟩ := hg v hv hvn
  have hz : pairRead (plusLabel x a) v = 0 := funext ((pairBit_zero v _).mp hv₁)
  exact ⟨hd,x,y,hx,hy,a,b,(readsKernel_of_onto hd (h.two_span hu hv h₁ hz h₂)).1⟩

end XuGap

#print axioms XuGap.chargedOverlap.line_span
#print axioms XuGap.chargedOverlap.two_span
#print axioms XuGap.readsKernel_of_onto
#print axioms XuGap.chargedOverlap.markedKernel_of_profiles
