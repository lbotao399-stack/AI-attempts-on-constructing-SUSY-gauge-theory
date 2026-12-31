import ChargeLimit.CompactTests

/-! A single nonzero connected two-point function supplies a compact
right insertion which cannot create a multiple of the vacuum. -/
noncomputable section
open Paper Filter
open scoped Topology InnerProductSpace
namespace ChargeLimit.Physical
variable {T : QuantumTheory}

def Connected (V : Kinematics T) : Prop :=
  ∃ f g : Test, T.twoPoint (vacuum V) f g ≠ 0

lemma connected_of_interacting (V : Kinematics T) (hi : Interacting T) : Connected V :=
  (hi (vacuum V) rfl).1

lemma twoPoint_right (W : IsWightman T) (f : Test) :
    Continuous (fun g => T.twoPoint (vacuum (kin W)) f g) := by
  have h (g : Test) :
      ⟪((vacuum (kin W)):T.H),(T.field (.bilinear false) f (T.field (.bilinear true) g (vacuum (kin W))):T.H)⟫_ℂ =
      ⟪(dagger T (.bilinear false) f (vacuum (kin W)):T.H),(T.field (.bilinear true) g (vacuum (kin W)):T.H)⟫_ℂ :=
    (field_adj (kin W) _ _ _ _).symm
  simp only [QuantumTheory.twoPoint,h]
  apply Continuous.sub
  · exact W.tempered _ _ _
  · exact continuous_const.mul (W.tempered _ _ _)

lemma factorization (W : IsWightman T) (f g : Test)
    (h : ∃ z : ℂ, (T.field (.bilinear true) g (vacuum (kin W)):T.H) = z • T.vacuum) :
    T.twoPoint (vacuum (kin W)) f g = 0 := by
  obtain ⟨z,hz⟩ := h
  have he : T.field (.bilinear true) g (vacuum (kin W)) = z • (vacuum (kin W)) := Subtype.ext hz
  have hu : ⟪((vacuum (kin W)):T.H),((vacuum (kin W)):T.H)⟫_ℂ = 1 := by
    change ⟪T.vacuum,T.vacuum⟫_ℂ = 1
    rw [inner_self_eq_norm_sq_to_K,W.vacuum_unit,RCLike.ofReal_one,one_pow]
  simp only [QuantumTheory.twoPoint,he,map_smul,Submodule.coe_smul,inner_smul_right,
    hu,one_mul,mul_comm z,sub_self]

theorem Connected.witness (W : IsWightman T) (h : Connected (kin W)) :
    ∃ g : Test, HasCompactSupport (⇑g) ∧
      ¬ ∃ z : ℂ, (T.field (.bilinear true) g (vacuum (kin W)):T.H) = z • T.vacuum := by
  obtain ⟨f,g,hn⟩ := h
  have ht := (twoPoint_right W f).continuousAt.tendsto.comp (cut_tendsto g)
  obtain ⟨n,he⟩ := (ht.eventually (isOpen_ne.mem_nhds hn)).exists
  exact ⟨cut n g,(isCompact_closedBall (0:X) _).of_isClosed_subset
    (isClosed_tsupport _) (cut_support n g),fun hx => he (factorization W _ _ hx)⟩

end ChargeLimit.Physical
