import ChargeLimit.AuxiliaryParts

/-! Integrate an auxiliary site in the presence of arbitrary physical
right factors. A spin contraction is the sole contact term, including
for a mixed field with arbitrary complex coefficients. -/
noncomputable section
open Paper
namespace ChargeLimit.Finite
variable {N : ℕ+} {x : Lattice N} {Y : Double N} {J : Double N →ₗ[ℂ] ℂ}

def Six : Prop :=
  ∀ u : Bool, ∑ α, ∑ β, ∑ _a : Fin 3, coefficient u α β * chargeConj β α = -6

def atSite (J : Double N →ₗ[ℂ] ℂ) (Y : Double N) (A : Grassmann N)
    (F : Grassmann N →ₐ[ℂ] Double N) : Grassmann N →ₗ[ℂ] ℂ where
  toFun X := J (Y * F X * physical N A)
  map_add' X X' := by rw [map_add F,mul_add,add_mul,map_add]
  map_smul' z X := by rw [map_smul F,mul_smul_comm,smul_mul_assoc,map_smul]; rfl

lemma Parts.local_pair (h : Parts J) (ha : Apart x Y) (A : Grassmann N)
    (α β : Fin 4) (a : Fin 3) :
    atSite J Y A (shiftedField N) (gluino (x,α,a) * gluino (x,β,a)) =
      atSite J Y A (physical N) (gluino (x,α,a) * gluino (x,β,a)) +
      chargeConj β α * atSite J Y A (physical N) 1 := by
  have he := h.double ha (p:=(x,α,a)) (q:=(x,β,a)) rfl rfl A
  simpa only [atSite,LinearMap.coe_mk,AddHom.coe_mk,map_one,mul_one,
    onSpin,Matrix.of_apply,if_true,Matrix.one_apply_eq] using he

theorem Parts.field (h : Parts J) (hs : Six) (ha : Apart x Y)
    (U : GaugeField (N*2)) (l : Paper.Field) (A : Grassmann N) :
    atSite J Y A (shiftedField N) (bare x U l) =
      atSite J Y A (physical N) (latticeField x U l) := by
  cases l with
  | strength ρ σ α =>
    simp only [bare,latticeField,map_sum,map_smul]
    exact Finset.sum_congr rfl fun i _ => congrArg (_ • ·) (h.single ha (p:=(x,α,i)) rfl A)
  | bilinear u =>
    let S := atSite J Y A (physical N)
    change _ = S (bare x U (.bilinear u) - 6 • (1 : Grassmann N))
    simp only [bare,map_sub,map_sum,map_smul,h.local_pair ha,smul_eq_mul,
      mul_add,Finset.sum_add_distrib,map_nsmul]
    have hz := congrArg (· * S 1) (hs u)
    simp only [Finset.sum_mul,mul_assoc] at hz
    rw [hz]
    simp only [S]
    ring

theorem Parts.mixed (h : Parts J) (hs : Six) (ha : Apart x Y) (Z : MatrixZ)
    (U : GaugeField (N*2)) (l : Paper.Field) (A : Grassmann N) :
    J (Y * shiftedField N (raw Z x U l) * physical N A) =
      J (Y * physical N (mixed Z x U l) * physical N A) := by
  change atSite J Y A (shiftedField N) _ = atSite J Y A (physical N) _
  simp only [raw,Finite.mixed,map_sum,map_smul,h.field hs ha]

end ChargeLimit.Finite
