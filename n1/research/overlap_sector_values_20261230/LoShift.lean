import LoHeat
import LoStable

/-!
# A common Euclidean translation of two words preserves every fixed-vector read
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory GoT.BorelCalculus
open MixedVacuum VacuumCorner
namespace LorentzGerm
variable {T : Theory}

theorem frozen {K : ℝ → T.H →L[ℂ] T.H} (h : Heat T K) {v : T.H} (p : Fixed T v)
    (w : T.H) {t : ℝ} (g : 0 ≤ t) : ⟪v,K t w⟫_ℂ = ⟪v,w⟫_ℂ := by
  choose μ f k c b using h
  have r : ∀ y x, ⟪y,T.U.trans x y⟫_ℂ = ∫ q, character x q ∂μ y := c
  have eq : K t = read f r (multiplier t) := by
    apply op_ext
    intro y
    rw [read_self f r (bounded g),on_cone t (k y),b y t g]
  have d := Meas.smul ⟪v,w⟫_ℂ (Meas.base (Measure.dirac (0:E4)))
  have step (x : E4) : B μ (character x) v w =
      ⟪v,w⟫_ℂ * ∫ z, character x z ∂Measure.dirac (0:E4) := by
    rw [B_char r]
    have e := (T.U.trans x).inner_map_map v w
    rw [p x] at e
    rw [e]
    simp [character]
  rw [eq,read_B f r (bounded g),Meas.ext (B_meas f v w) d step (bounded g)]
  simp [multiplier]

theorem shift : ShiftClaim := by
  intro T K h E e v w a
  obtain ⟨x,t,u,i,j,z⟩ := a
  apply Subtype.ext
  apply fixed_eq (e v).1 (e w).1
  intro y p
  rw [(e v).2 _ p,(e w).2 _ p,← frozen h p v i,← frozen h p w j,z]
  have k := (T.U.trans x).inner_map_map y (K u w)
  rwa [p x] at k

#print axioms LorentzGerm.frozen
#print axioms LorentzGerm.shift
end LorentzGerm
