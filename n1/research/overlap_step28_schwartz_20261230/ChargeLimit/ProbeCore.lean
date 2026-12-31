import ChargeLimit.ProbeLimit
import ChargeLimit.Transfer

/-! The countable tests can be evaluated on the given sector. Transport
to the polynomial domain requires no a priori closability of charges. -/
noncomputable section
open Paper
open scoped InnerProductSpace
namespace ChargeLimit.Physical.TestFamily
open CoreDomain
variable (B : TestFamily) {T : QuantumTheory} (V : Kinematics T)
    (V' : Kinematics (model V))

lemma pair_on_core {J' K' : ℕ → Op (model V)} {J K : ℕ → Op T}
    (hJ : Lifted V J' J) (hK : Lifted V K' K) (k : Fin 4 → ℂ) (p : B.Probe) :
    B.pairTest V' J' K' k p ↔ B.pairTest V J K k p := by
  unfold Lifted at hJ hK
  simp only [pairTest,spectator,doubleAt,incl_drift V,incl_inner V,twice,δ,
    LinearMap.add_apply,LinearMap.sub_apply,Module.End.mul_apply,LinearMap.smul_apply,
    map_add,map_sub,map_smul,incl_field,incl_vec,hJ,hK]

theorem checks_on_core (z y w : ℂ) (k : Fin 2 → Fin 2 → Fin 4 → ℂ) (p : B.Probe) :
    B.Checks V' z y w k p ↔ B.Checks V z y w k p := by
  have he : (∀ α : Fin 4,
      ⟪(B.spectator V' p.2.2.1:(model V).H),
        (divCurrent (model V) z y α p.2.1 (B.spectator V' p.2.2.2):(model V).H)⟫_ℂ = 0) ↔
      ∀ α : Fin 4, ⟪(B.spectator V p.2.2.1:T.H),
        (divCurrent T z y α p.2.1 (B.spectator V p.2.2.2):T.H)⟫_ℂ = 0 := by
    simp only [spectator,incl_inner V,incl_div,incl_vec]
  have hs : (∀ (α : Fin 2) (b : Bool),
      ⟪(B.spectator V' p.2.2.1:(model V).H),
        (singleAt (model V) z y α p.1 b p.2.1 (B.spectator V' p.2.2.2):(model V).H)⟫_ℂ =
        variation (model V) w α b p.2.1 (B.spectator V' p.2.2.1) (B.spectator V' p.2.2.2)) ↔
      ∀ (α : Fin 2) (b : Bool), ⟪(B.spectator V p.2.2.1:T.H),
        (singleAt T z y α p.1 b p.2.1 (B.spectator V p.2.2.2):T.H)⟫_ℂ =
        variation T w α b p.2.1 (B.spectator V p.2.2.1) (B.spectator V p.2.2.2) := by
    simp only [spectator,singleAt,incl_variation V,incl_inner V,δ,LinearMap.sub_apply,
      Module.End.mul_apply,LinearMap.smul_apply,map_sub,map_smul,incl_field,incl_vec,
      leftTest,incl_current]
  have hm (α β) := B.pair_on_core V V' (left_lift V z y α) (right_lift V z y β)
    (k α β) p
  have hz (α β) := B.pair_on_core V V' (left_lift V z y α) (left_lift V z y β) 0 p
  constructor
  · intro h
    exact ⟨he.mp h.div,hs.mp h.single,fun a b => (hm a b).mp (h.mixed a b),
      fun a b => (hz a b).mp (h.zero a b)⟩
  · intro h
    exact ⟨he.mpr h.div,hs.mpr h.single,fun a b => (hm a b).mpr (h.mixed a b),
      fun a b => (hz a b).mpr (h.zero a b)⟩

theorem pass_on_core (z y w : ℂ) (p : B.Probe) :
    B.Pass V' z y w p ↔ B.Pass V z y w p :=
  B.checks_on_core V V' z y w mixedWeight p

theorem all_tests (W : IsWightman T) (z y w : ℂ) :
    WardData (kin W) z y w ↔
      w ≠ 0 ∧ Cells.trace (kin W) z y = 0 ∧ ∀ p, B.Pass (kin W) z y w p := by
  let V' := kin (wightman (kin W) W)
  rw [← ward_data (kin W) V',B.on_words (W:=wightman (kin W) W) (word_domain (kin W) (base W)),CoreDomain.trace]
  exact and_congr_right' (and_congr_right' (forall_congr' (B.pass_on_core (kin W) V' z y w)))

end ChargeLimit.Physical.TestFamily
