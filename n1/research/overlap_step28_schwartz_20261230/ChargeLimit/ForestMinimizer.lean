import ChargeLimit.ForestRooted

/-! The unique rooted linear minimizer and a volume-uniform stability estimate in edge mass. -/
noncomputable section
open Paper
namespace ChargeLimit.Forest
open Whitney (Bit root node lo hi lo_self hi_self lo_ne hi_ne)
variable {N : ℕ+} {i j k : Fin 4} {x : Lattice N} {b d : Bit}

open Whitney (Sites Edges down grad curl edgeMass energy)
open Multiplicative (ofAdd toAdd)
variable {A B : Edges (N*2)} {p : Whitney.Scalar (N*2)}

open Whitney (minimizing restriction exterior schur)

theorem exists_opt (B : Edges N) :
    ∃ D : Edges (N*2), TreeFixed D ∧ down D = B ∧ curl D = minimizing N B := by
  obtain ⟨D,hc,hd⟩ := Whitney.attained B
  exact ⟨_,canonical D,((based D).preserve D).trans hc,(exact_curl D _).trans hd⟩

def chosen (B : Edges N) : Edges (N*2) := (exists_opt B).choose

lemma opt_fixed (B : Edges N) : TreeFixed (chosen B) := (exists_opt B).choose_spec.1
lemma opt_down (B : Edges N) : down (chosen B) = B := (exists_opt B).choose_spec.2.1
lemma opt_curl (B : Edges N) : curl (chosen B) = minimizing N B := (exists_opt B).choose_spec.2.2

theorem excess (h : TreeFixed A) :
    edgeMass (A-chosen (down A)) ≤ 32 * (energy A - schur (down A)) := by
  have he := stability h (opt_fixed (down A)) (opt_down _).symm
  rw [opt_curl] at he
  linarith only [he,Whitney.pythagoras (A:=down A) (a:=A) rfl]

theorem unique_minimum (B : Edges N) :
    ∃! D : Edges (N*2), TreeFixed D ∧ down D = B ∧ energy D = schur B := by
  refine ⟨chosen B,⟨opt_fixed B,opt_down B,(Whitney.equality (opt_down B)).mpr (opt_curl B)⟩,?_⟩
  rintro D ⟨h,hc,he⟩
  exact determine h (opt_fixed B) (hc.trans (opt_down B).symm)
    (((Whitney.equality hc).mp he).trans (opt_curl B).symm)

def sectionMap (N : ℕ+) : Edges N →ₗ[ℝ] Edges (N*2) where
  toFun := chosen
  map_add' := by
    intro B C
    apply determine (opt_fixed _)
    · intro x b i h
      simp only [Pi.add_apply,opt_fixed B x b i h,opt_fixed C x b i h,add_zero]
    · rw [opt_down,show down (chosen B+chosen C) = down (chosen B)+down (chosen C) from
        map_add (restriction N) _ _,opt_down,opt_down]
    rw [opt_curl,map_add,show curl (chosen B+chosen C) = curl (chosen B)+curl (chosen C)
      from map_add (exterior (N*2)) _ _,opt_curl,opt_curl]
  map_smul' := by
    intro r B
    rw [RingHom.id_apply]
    apply determine (opt_fixed _)
    · intro x b i h
      simp only [Pi.smul_apply,opt_fixed B x b i h,smul_zero]
    · rw [opt_down,show down (r • chosen B) = r • down (chosen B) from
        map_smul (restriction N) _ _,opt_down]
    rw [opt_curl,map_smul,show curl (r • chosen B) = r • curl (chosen B)
      from map_smul (exterior (N*2)) _ _,opt_curl]

end ChargeLimit.Forest
