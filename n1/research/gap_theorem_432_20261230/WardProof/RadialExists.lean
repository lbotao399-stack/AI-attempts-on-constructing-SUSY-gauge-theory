import WardDag.RadialExists
import WardLib.ModelLorentz
import WardLib.ShortPair

open GoT GoT.Ward Matrix Complex

open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace GoT.WardProof

namespace RadialExists

open GoT.WardLib GoT.WardLib.ShortPair

variable {T : Theory} (M : Model T)

theorem mem_oneForm (Di : Ward.Dictionary) (h : Core T) (w z) : M.F.oneForm w z ∈ R₀ T 7 :=
  XuGap.spin_mem _ (fun i => Submodule.smul_mem _ _ (mem_bar M Di h i (Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (XuGap.pauli_mem _ (fun k => mem_J M h k.1 k.2) j)))) z

theorem mem_ray (Di : Ward.Dictionary) (h : Core T) (u) : M.F.rayCurrent u ∈ R₀ T 7 := by
  refine Submodule.smul_mem _ _ ?_
  have e (i j k : Fin 2) : M.F.rightHook.bar j (M.F.rightHook.J i k) ∈ R₀ T 7 := mem_bar M Di h j (mem_J M h i k)
  simp only [XuGap.onRay, XuGap.HookFrame.currentForm, XuGap.spinColumn, XuGap.spinEval, LinearMap.coe_mk,
    AddHom.coe_mk, LinearMap.add_apply, LinearMap.smul_apply]
  have s := fun c {v : Lab T} (hv : v ∈ R₀ T 7) => Submodule.smul_mem (R₀ T 7) c hv
  have a := fun {v w : Lab T} (hv : v ∈ R₀ T 7) (hw : w ∈ R₀ T 7) => Submodule.add_mem (R₀ T 7) hv hw
  exact a (s _ (a (s _ (a (s _ (e _ _ _)) (s _ (e _ _ _)))) (s _ (a (s _ (e _ _ _)) (s _ (e _ _ _))))))
    (s _ (a (s _ (a (s _ (e _ _ _)) (s _ (e _ _ _)))) (s _ (a (s _ (e _ _ _)) (s _ (e _ _ _))))))

theorem mem_mixed (LA : Stmt.LabelAlgebra) (Di : Ward.Dictionary) (h : Core T) (d i k) : M.F.mixedB d i k ∈ R₀ T 8 := by
  unfold XuGap.PointMultiplet.mixedB XuGap.PointMultiplet.slotA
  rw [map_smul]
  refine Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (mem_Q M LA h _ (mem_q M Di h _ (mem_j M h _ _)))))
    (Submodule.smul_mem _ _ ?_)
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (mem_deriv M Di h _ _ (mem_j M h _ _)))
    (Submodule.smul_mem _ _ (mem_deriv M Di h _ _ (mem_j M h _ _)))

variable {M}

theorem mem_site (h : Core T) (Fr : Frame M) (Y : XuGap.SpecialTensor Fr.R) {u} (hu : XuGap.spinRay u 0 = 1) :
    Y.site u ∈ R₀ T 8 := by
  obtain ⟨g, hg⟩ := Fr.B.frame_rotation hu
  obtain ⟨B, b, hB, -⟩ := M.top
  rw [XuGap.SpecialTensor.site, ← (XuGap.SpinKinematics.referenceColumns hg).1, ← Y.rotate, Y.anchor, hB,
    Fr.act g (ModelLorentz.cA g) B 0 (ModelLorentz.cA_val g)]
  exact ⟨_, h.rot_dim _ _ _ b, rfl⟩

theorem mem_primitive (LA : Stmt.LabelAlgebra) (Di : Ward.Dictionary) (h : Core T) (Fr : Frame M) (Y : XuGap.SpecialTensor Fr.R) {u}
    (hu : XuGap.spinRay u 0 = 1) (x) : Y.primitive u x ∈ R₀ T 8 := by
  have hs := mem_site h Fr Y hu
  unfold XuGap.SpecialTensor.primitive XuGap.PointMultiplet.velocityB
  refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (XuGap.pauli_mem _ (fun i => ?_) j)
  refine XuGap.spin_mem (R₀ T 8) (fun k => ?_) u
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ (mem_mixed M LA Di h _ _ _))
  unfold XuGap.altEntry
  split_ifs
  exacts [Submodule.zero_mem _, hs, Submodule.neg_mem _ hs]

end RadialExists

open RadialExists GoT.WardLib GoT.WardLib.ShortPair

theorem RadialExists : GoT.Stmt.LabelAlgebra → GoT.Ward.ShortOperator → GoT.Ward.Dictionary → GoT.Ward.PairDictionary →
    GoT.Ward.RadialExists := by
  intro LA SO Di PD T h M Fr Y
  have up {n : ℕ} (k : n ≤ 10) {v : Lab T} (hv : v ∈ R₀ T n) : v ∈ R₀ T 10 := R₀_mono h k hv
  have s : M.s ∈ R₀ T 10 := up (by omega) ⟨T.φb, h.φ_dim.2, rfl⟩
  refine ⟨fun x hx u hu _ => ?_, fun x₀ h0 i => ?_⟩
  · exact logM_short h SO PD s (up (by omega) (mem_ray M Di h u)) (up (by omega) (mem_oneForm M Di h _ _))
      (up (by omega) (mem_primitive LA Di h Fr Y hu x)) hx
  · exact logN_short h SO PD s (up (by omega) (mem_oneForm M Di h _ _)) (XuGap.halfSite_norm h0)

end GoT.WardProof
