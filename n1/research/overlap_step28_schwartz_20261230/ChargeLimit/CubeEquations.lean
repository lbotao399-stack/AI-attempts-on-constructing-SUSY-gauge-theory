import ChargeLimit.CubeMoved

/-! Each compressed 8 by 24 intertwining equation is equivalent
to the corresponding signed condition on all indices. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Cube
variable {i j r s μ : Fin 4} {c : Bool}
variable {A B : Kernel}

lemma Rows.equation (h : Rows c A) (i j μ : Fin 4) (a : Fin 2) (q : Pair) (b : Fin 4) :
    (Y c i j * pack c A) (Equiv.swap i j μ,a) (q,b) =
      (pack c A * X i j) (Equiv.swap i j μ,a) (q,b) ↔
    pack c (lhs i j A) (μ,a) (q,b) = pack c (rhs i j A) (μ,a) (q,b) := by
  rw [h.Y_mul,h.mul_X,signed_eq,pack_apply,pack_apply,rhs,Matrix.smul_apply]
  rfl

theorem Rows.compress (h : Rows c A) (i j : Fin 4) :
    Y c i j * pack c A = pack c A * X i j ↔ Moves A i j := by
  constructor
  · intro he
    have hd : pack c (lhs i j A) = pack c (rhs i j A) := by
      ext ⟨μ,a⟩ ⟨q,b⟩
      exact (h.equation i j μ a q b).mp (by rw [he])
    have hh := (h.lhs_rows i j).ext (h.rhs_rows i j) hd
    intro μ r s
    exact congrFun (congrFun (congrFun hh μ) r) s
  intro hm
  have hh : lhs i j A = rhs i j A := funext fun μ => funext fun r =>
    funext fun s => hm μ r s
  ext ⟨ν,a⟩ ⟨q,b⟩
  obtain ⟨μ,rfl⟩ := (Equiv.swap i j).surjective ν
  exact (h.equation i j μ a q b).mpr (by rw [hh])

def Intertwines (c : Bool) (C : Coeff) :=
  ∀ i j : Fin 4, i < j → Y c i j * C = C * X i j

lemma Current.pack (h : Current c A) : Intertwines c (pack c A) :=
  fun i j hij => (h.rows.compress i j).mpr (h.move i j hij)

lemma Intertwines.unpack {C : Coeff} (h : Intertwines c C) :
    Current c (Cube.unpack c C) := by
  have hr := unpack_rows c C
  refine ⟨hr.skew,hr.chiral,fun i j hij => (hr.compress i j).mp ?_⟩
  rw [pack_unpack]
  exact h i j hij

end ChargeLimit.Cube
