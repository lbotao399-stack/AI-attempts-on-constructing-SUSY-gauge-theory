import ChargeLimit.WardEvaluation
import ChargeLimit.LocalMoments
import ChargeLimit.SpectrumTests

/-! The scalar tests are an exact criterion on the word domain.
In a cyclic realization they already force the forward spectrum.
No spectrum, uniqueness or tube assumption occurs in this implication. -/
noncomputable section
open Paper
open scoped InnerProductSpace
namespace ChargeLimit.GNS.Ward
open Physical Ordered Realization CoreDomain
variable {T : QuantumTheory} {W : SectorBase T}
  {m : Word → ℂ} {z y w : ℂ}

lemma square_zero (W : SectorBase T) (n : ℕ) (f : Test) (s : Slot) (v : Word) :
    square (vacuumNumber (kinBase W)) (equation z y w n f s (ket v)) = 0 ↔
      Moment.operator n f z y w 1 s T (vec (kinBase W) v) = 0 := by
  rw [square_eval W,← domainEval_val,equation_eval,domainEval_ket,sq_eq_zero_iff,norm_eq_zero]
  exact ⟨fun h => Subtype.ext h,fun h => by rw [h,Submodule.coe_zero]⟩

theorem core (D : WordCore W) :
    Tests (vacuumNumber (kinBase W)) z y w ↔ WardData (kinBase W) z y w := by
  rw [insertion_iff D]
  constructor
  · intro h
    refine ⟨h.nonzero,(vacuum_eval _ _ _).symm.trans h.vacuum,?_⟩
    intro n f hf s
    have ha := (Moment.operator_form n (supported.compact hf) z y w 1 s).degree
    apply compact_operator D (Moment.mate_adj ha (kinBase W))
    intro u v _ hv
    rw [(square_zero W n f s v).mp (h.equations n f hf s v hv),
      Submodule.coe_zero,inner_zero_right]
  rintro ⟨hw,ht,he⟩
  refine ⟨hw,(vacuum_eval _ _ _).trans ht,?_⟩
  intro n f hf s v _
  rw [square_zero W,he n f hf s,LinearMap.zero_apply]

theorem criterion (W : SectorBase T) :
    Tests (vacuumNumber (kinBase W)) z y w ↔ WardData (kinBase W) z y w := by
  let V := kinBase W
  let U := kinBase (prior V W)
  have he : vacuumNumber U = vacuumNumber V := by
    funext v
    exact congrArg (fun b : T.domain => ⟪T.vacuum,(b:T.H)⟫_ℂ) (incl_vec V U v)
  rw [← he,core (word_domain V W)]
  exact ward_data V U z y w

theorem Tests.spectrum (W : SectorBase T)
    (h : Tests (vacuumNumber (kinBase W)) z y w) : SpectrumCondition T := by
  have hw := (criterion W).mp h
  exact ConeTests.spectrum W (z:=z) (y:=y) ⟨hw.conserved,hw.trace,hw.mixed⟩

theorem Tests.spectral (hl : LocalMoments m) (h : Tests m z y w) : SpectralMoments m := by
  obtain ⟨T,W,_,he⟩ := hl.cyclic
  refine ⟨hl.fields,hl.invariant,?_⟩
  rw [← he] at h ⊢
  exact Realization.energy W (h.spectrum W)

end ChargeLimit.GNS.Ward
