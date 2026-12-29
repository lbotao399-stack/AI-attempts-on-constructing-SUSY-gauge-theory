import WardDag.RadialExists
import WardLib.ShortPair
import WardLib.ModelLorentz
open GoT GoT.Ward Matrix Complex
open scoped InnerProductSpace ComplexConjugate
noncomputable section
namespace GoT.WardProof
namespace RadialExists
open GoT.WardLib GoT.WardLib.ShortPair
variable {T : Theory} (M : Model T)

/-- Labels without number part. -/
abbrev R₀ (T : Theory) : Submodule ℂ (Lab T) := LinearMap.range (LabRot.inl T)

theorem mem_oneForm (Di : Ward.Dictionary) (h : SYM T) (w z) : M.F.oneForm w z ∈ R₀ T :=
  XuGap.spin_mem _ (fun i => Submodule.smul_mem _ _ (mem_bar M Di h i _)) z

theorem mem_ray (Di : Ward.Dictionary) (h : SYM T) (u) : M.F.rayCurrent u ∈ R₀ T := by
  refine Submodule.smul_mem _ _ ?_
  have e (i j k : Fin 2) : M.F.rightHook.bar j (M.F.rightHook.J i k) ∈ R₀ T := mem_bar M Di h j _
  simp only [XuGap.onRay, XuGap.HookFrame.currentForm, XuGap.spinColumn, XuGap.spinEval, LinearMap.coe_mk,
    AddHom.coe_mk, LinearMap.add_apply, LinearMap.smul_apply]
  have s := fun c {v : Lab T} (hv : v ∈ R₀ T) => Submodule.smul_mem (R₀ T) c hv
  have a := fun {v w : Lab T} (hv : v ∈ R₀ T) (hw : w ∈ R₀ T) => Submodule.add_mem (R₀ T) hv hw
  exact a (s _ (a (s _ (a (s _ (e _ _ _)) (s _ (e _ _ _)))) (s _ (a (s _ (e _ _ _)) (s _ (e _ _ _))))))
    (s _ (a (s _ (a (s _ (e _ _ _)) (s _ (e _ _ _)))) (s _ (a (s _ (e _ _ _)) (s _ (e _ _ _))))))

theorem mem_mixed (Di : Ward.Dictionary) (h : SYM T) (d i k) : M.F.mixedB d i k ∈ R₀ T := by
  unfold XuGap.PointMultiplet.mixedB XuGap.PointMultiplet.slotA
  rw [map_smul]
  refine Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (mem_Qq M Di h _ _ _)))
    (Submodule.smul_mem _ _ ?_)
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (mem_deriv M Di h _ _ _))
    (Submodule.smul_mem _ _ (mem_deriv M Di h _ _ _))

variable {M}
theorem mem_site (Fr : Frame M) (Y : XuGap.SpecialTensor Fr.R) {u} (hu : XuGap.spinRay u 0 = 1) :
    Y.site u ∈ R₀ T := by
  obtain ⟨g, hg⟩ := Fr.B.frame_rotation hu
  obtain ⟨B, -, hB, -⟩ := M.top
  rw [XuGap.SpecialTensor.site, ← (XuGap.SpinKinematics.referenceColumns hg).1, ← Y.rotate, Y.anchor, hB,
    Fr.act g (ModelLorentz.cA g) B 0 (ModelLorentz.cA_val g)]
  exact ⟨_, rfl⟩

theorem mem_primitive (Di : Ward.Dictionary) (h : SYM T) (Fr : Frame M) (Y : XuGap.SpecialTensor Fr.R) {u}
    (hu : XuGap.spinRay u 0 = 1) (x) : Y.primitive u x ∈ R₀ T := by
  have hs := mem_site Fr Y hu
  unfold XuGap.SpecialTensor.primitive XuGap.PointMultiplet.velocityB
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (XuGap.pauli_mem _ (fun i => ?_) j)
  refine XuGap.spin_mem (R₀ T) (fun k => ?_) u
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ (mem_mixed M Di h _ _ _))
  unfold XuGap.altEntry
  split_ifs
  exacts [Submodule.zero_mem _, hs, Submodule.neg_mem _ hs]
end RadialExists
open RadialExists GoT.WardLib GoT.WardLib.ShortPair

theorem RadialExists : GoT.Ward.ShortOperator → GoT.Ward.Dictionary → GoT.Ward.PairDictionary →
    GoT.Ward.RadialExists := by
  intro SO Di PD T h M Fr Y
  have s : M.s ∈ R₀ T := ⟨T.φb, rfl⟩
  refine ⟨fun x hx u hu _ => ?_, fun x₀ h0 i => ?_⟩
  · exact logM_short h SO PD s (mem_ray M Di h u) (mem_oneForm M Di h _ _) (mem_primitive Di h Fr Y hu x) hx
  · exact logN_short h SO PD s (mem_oneForm M Di h _ _) (XuGap.halfSite_norm h0)
end GoT.WardProof
