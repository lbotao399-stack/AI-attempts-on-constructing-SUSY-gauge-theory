import PhysicalSector.Chart

/-! Recover the actual coefficient in ChargeExists. The radius can be
chosen before the two spectator words and the tolerance. -/
noncomputable section
open Filter Topology MeasureTheory GoT GoT.Ward GoT.WardLib
open GoT.WardLib.ModelCharges GoT.WardLib.StressCharge XuGap.NativeSchwartz
namespace PhysicalSector

variable {T : Theory} {M : Model T} {ξ w : ℂ}

theorem eventually_equal (h : SYM T) (a : Matched M ξ w) :
    ∀ i (g : XuGap.SpaceTest), HasCompactSupport ⇑g → ∀ j,
      ∀ᶠ r : ℝ in atTop, stressAction M.C (2 * M.c) i g j r =
        momentumAction (Z := M.Z) i g j := by
  rintro ⟨p, l⟩ g hg j
  obtain ⟨⟨V, z⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ l
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    WardProof.StressOrdinary T h j (part T p V) g hg] with r h1 hS
  refine LinearMap.ext fun x => Subtype.ext ?_
  let A := (M.Z.fields.smear (p, lab T V z) g).act
  let X := stressForm M.C (2 * M.c) j 0 (fixedWindow r)
  have hA (y) : low M (A y) = T.field (part T p V) g (low M y) +
      ((if p then 0 else z) * ∫ x, g x) • low M y :=
    Subtype.ext ((ModelPinned.smear_pinned M p V z g hg y (low M y) rfl).trans (by rw [ext_apply]))
  have hX (y) : low M (X y) = T.field (T.momentumDensity j) (win r h1) (low M y) :=
    Subtype.ext (a.stress j r h1 y)
  have hP (y) : low M (M.Z.fields.raisedP j y) = T.U.P j (low M y) :=
    Subtype.ext (raised h M j y)
  have k := congrArg (fun B : Module.End ℂ T.U.smooth => B (low M x))
    (hS (win r h1) (win_profile r h1))
  simp only [LinearMap.sub_apply, Module.End.mul_apply] at k
  have k' : low M (X (A x)) - low M (A (X x)) =
      low M (M.Z.fields.raisedP j (A x)) - low M (A (M.Z.fields.raisedP j x)) := by
    simp only [hA, hX, hP, map_add, map_smul]
    rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, k]
  exact congrArg (fun y : T.U.smooth => Complex.I • (y : T.H)) k'

theorem charge (h : SYM T) (a : Matched M ξ w) : weakNormalization M.C (2 * M.c) := by
  intro i g hg j u v ε he b
  obtain ⟨r, hr, e⟩ := ((eventually_ge_atTop b).and (eventually_equal h a i g hg j)).exists
  refine ⟨r, hr, ?_⟩
  erw [e, dist_self]
  exact he

#print axioms PhysicalSector.eventually_equal
#print axioms PhysicalSector.charge
end PhysicalSector
