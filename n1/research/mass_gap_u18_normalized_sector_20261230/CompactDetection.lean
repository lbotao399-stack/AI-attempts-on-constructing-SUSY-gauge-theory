import PhysicalSector.PointDagger
import Recon.Proof.FieldApprox
import LatticeDag.SectorNodes

/-! Restrict the real test index to compact support. Density and the
field bound preserve detection, including the identity summand. -/
noncomputable section
open MeasureTheory Filter Topology GoT GoT.Ward GoT.WardLib.ModelCharges
open scoped ComplexConjugate
namespace PhysicalSector

variable {T : Theory} (M : Model T)

theorem test_components (f : Test) (x : E4) :
    (M.C.test f).1.1 x = ((f x).re : ℂ) ∧ (M.C.test f).2.1 x = ((f x).im : ℂ) := by
  have r (g : RealTest) : (g.1 x).im = 0 := Complex.conj_eq_iff_im.mp (g.2 x)
  have hr := congrArg Complex.re (M.test f x)
  have hi := congrArg Complex.im (M.test f x)
  constructor
  · exact Complex.ext (by simpa [r] using hr.symm) (by simp [r])
  exact Complex.ext (by simpa [r] using hi.symm) (by simp [r])

theorem test_support (f : Test) (h : HasCompactSupport ⇑f) :
    HasCompactSupport ⇑(M.C.test f).1.1 ∧ HasCompactSupport ⇑(M.C.test f).2.1 := by
  constructor
  · exact h.mono fun x hx e => hx (by rw [(test_components M f x).1, e]; simp)
  exact h.mono fun x hx e => hx (by rw [(test_components M f x).2, e]; simp)

theorem ext_continuous (h : SYM T) (V : T.L) (z : ℂ) (u : T.U.smooth) :
    Continuous fun f : Test => (ext T (V, z) f u : T.H) := by
  have fields : LatticeGap.Fields T := { h with }
  have c : Continuous fun f : Test => (T.field V f u : T.H) := by
    simpa only [PoincareRep.energy, pow_zero, Module.End.one_apply] using
      LatticeDag.Sectors.field_cont fields V 0 u
  have i : Continuous fun f : Test => ∫ x, f x := by
    simpa only [SchwartzMap.integralCLM_apply] using
      (SchwartzMap.integralCLM ℂ (volume : Measure E4)).continuous
  simp only [ext_apply, Submodule.coe_add, Submodule.coe_smul]
  exact c.add ((continuous_const.mul i).smul continuous_const)

theorem smear_compact_eq (h : SYM T) (V W : T.L) (z w : ℂ) (p : Bool)
    (a : ∀ f : RealTest, HasCompactSupport ⇑f.1 →
      M.F.smear f p (lab T V z) = M.F.smear f p (lab T W w)) (f : RealTest) :
    M.F.smear f p (lab T V z) = M.F.smear f p (lab T W w) := by
  refine LinearMap.ext fun v => Subtype.ext ?_
  rw [M.smear f p V z v (low M v) rfl, M.smear f p W w v (low M v) rfl]
  obtain ⟨u, hu, c⟩ := Recon.exists_cut f.1
  refine tendsto_nhds_unique_of_eventuallyEq
    (((ext_continuous h (part T p V) (if p then 0 else z) (low M v)).tendsto _).comp hu)
    (((ext_continuous h (part T p W) (if p then 0 else w) (low M v)).tendsto _).comp hu) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have e : u t = (M.C.test (u t)).1.1 + Complex.I • (M.C.test (u t)).2.1 := by
    ext x; simpa using M.test (u t) x
  have r (g : RealTest) (hg : HasCompactSupport ⇑g.1) :=
    congrArg (fun A : Module.End ℂ M.J.resolution.smooth => (A v : T.H)) (a g hg)
  obtain ⟨c₁, c₂⟩ := test_support M (u t) (c t ht).1
  have r₁ := r _ c₁
  have r₂ := r _ c₂
  dsimp only at r₁ r₂
  rw [M.smear _ p V z v (low M v) rfl, M.smear _ p W w v (low M v) rfl] at r₁ r₂
  simp only [Function.comp_apply]
  rw [e]
  simp only [map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, Submodule.coe_add, Submodule.coe_smul, r₁, r₂]

theorem compact_detects (h : SYM T) {v w : Lab T}
    (a : ∀ f : RealTest, HasCompactSupport ⇑f.1 → ∀ p, M.F.smear f p v = M.F.smear f p w) :
    v = w := by
  obtain ⟨⟨V, z⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  obtain ⟨⟨W, u⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  exact M.F.detects fun f p => smear_compact_eq M h V W z u p (fun g hg => a g hg p) f

#print axioms PhysicalSector.test_components
#print axioms PhysicalSector.test_support
#print axioms PhysicalSector.ext_continuous
#print axioms PhysicalSector.smear_compact_eq
#print axioms PhysicalSector.compact_detects
end PhysicalSector
