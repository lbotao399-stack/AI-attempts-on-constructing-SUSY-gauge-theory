import ChargeLimit.MatrixPairing

/-! The adjoint of each compressed polynomial is a finite sum
of compressed polynomials. Compression does not preserve products. -/
noncomputable section
open Paper
open scoped InnerProductSpace
namespace ChargeLimit.Vacua.Family
open Physical Ordered GNS
variable {T : QuantumTheory} {W : SectorBase T} (F : Family W)

def symbol : Formal →ₗ[ℂ] (Fixed W →L[ℂ] Fixed W) :=
  Finsupp.linearCombination ℂ F.matrix

@[simp] lemma symbol_ket (w : Word) : F.symbol (ket w) = F.matrix w := by simp [symbol,ket]

lemma symbol_apply (v : Formal) (x : Fixed W) :
    F.symbol v x = project W (F.lift v x) := by
  induction v using atom_induction with
  | hz => simp
  | ha _ _ ih ik => rw [map_add,map_add,add_apply,add_apply,map_add,ih,ik]
  | hs z w => rw [map_smul,map_smul,symbol_ket,lift_ket,smul_apply,smul_apply,map_smul,matrix_apply]

lemma matrix_star (w : Word) : star (F.matrix w) = F.symbol (GNS.back w (ket [])) := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
    matrix_apply,project,(translations W).P_inner,symbol_apply,project,(translations W).inner_P,
    ← F.read_back,F.pairing,F.empty]

def dual (w : Word) := F.lift (GNS.back w (ket []))

lemma dual_image (w : Word) (x : Fixed W) : Image (product T w) x (F.dual w x) := by
  apply F.lift_image
  rw [polynomial_back,polynomial_ket,product,mul_one]
  exact (product_adj (kinBase W) w).symm

lemma projected_dual (w : Word) (x : Fixed W) : project W (F.dual w x) = star (F.matrix w) x := by
  rw [matrix_star,symbol_apply]
  rfl

lemma dual_inner (w : Word) (x y : Fixed W) :
    ⟪project W (F.dual w x),y⟫_ℂ = ⟪x,F.matrix w y⟫_ℂ := by
  rw [projected_dual,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]

lemma vanishing {A : Fixed W →L[ℂ] Fixed W}
    (h : ∀ x : Fixed W, (x:T.H) ∈ Accessible T → A x = 0) : A = 0 := by
  have he : A.ker = ⊤ := fixed_span W (isClosed_eq A.continuous continuous_const)
    (fun w hw => h _ (projected_accessible W (local_product T hw).1))
  exact ContinuousLinearMap.ext fun x => (show x ∈ A.ker by rw [he]; trivial)

end ChargeLimit.Vacua.Family
