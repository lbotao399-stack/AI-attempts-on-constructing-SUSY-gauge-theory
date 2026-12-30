import SectorGap.FitPair

/-!
# Recovering CommonExpansion with the original exponents

The values of the functionals outside their separated domains are
irrelevant. Refining a numerical rectangle preserves its readings but
supplies the additional convergence data used in the comparison.
-/

noncomputable section
namespace SectorGap.Fit
open Filter Topology GoT LatticeGap LatticeGap.Xi LatticeDag
open LatticeDag.Xi LatticeDag.FieldNodes LatticeDag.Split
open LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel Handoff

variable {P : Programme} {E : Euclid P} {X : Auxiliary P}
  {s : Selection P.R} {q e : ℕ → ℕ} {ω ν : Word (P.limit s).T.L → ℂ}

theorem scales_iff (B : Built s.S (E.G s) (E.o s) (P.limit s))
    (H : Chart X s (E.o s)) (par : OneMap.ParityOfLabels P)
    {t : ∀ n, Table n} (ht : ∀ n, Calibrated X s (t n))
    (hq : StrictMono q) (he : StrictMono e) (cv : Converges X s q e)
    (lim : Limits X.d (lattice X s q e) (target s ω ν))
    {r : ℕ → ℝ} (hp : ∀ j, 0 < r j) (hr : Tendsto r atTop (𝓝 0)) :
    AtScales X s t q e r ↔ CommonExpansion (P.limit s).T X.d ω ν r := by
  obtain ⟨z⟩ := slice cv
  have lin := front_limit H z hq he lim
  have pos (n m k j : ℕ) : 0 < rate n m k r j := Real.rpow_pos_of_pos (hp j) _
  have comp (n m k : ℕ) (p : Profiles) (v w : Label) :=
    (scalar_iff (p := p) (v := v) (w := w) (r := r) (x := columns (t k)) lim
      (pos n m k)).trans
        (one_pair (t k) (ht k) B.onto (B.dim k) H lin lim hp hr (rate n m k r) p v w)
  constructor
  · intro h n m k even V hV W hW pV pW a b f sep hc radial norm
    obtain ⟨v,hv,rfl,pv⟩ := pure_representative par (B.dim n) hV pV
    obtain ⟨w,hw,rfl,pw⟩ := pure_representative par (B.dim m) hW pW
    let p : Profiles := ⟨a,b,f,sep,hc,radial,norm⟩
    exact (comp n m k p v w).mp (h n m k even v hv w hw pv pw p)
  · intro h n m k even v hv w hw pv pw p
    have hv' : (P.limit s).read v ∈ (P.limit s).T.dim n :=
      (B.dim n).symm ▸ (show (P.limit s).read v ∈ (Label.dim n).map (P.limit s).read from ⟨_,hv,rfl⟩)
    have hw' : (P.limit s).read w ∈ (P.limit s).T.dim m :=
      (B.dim m).symm ▸ (show (P.limit s).read w ∈ (Label.dim m).map (P.limit s).read from ⟨_,hw,rfl⟩)
    exact (comp n m k p v w).mpr (h n m k even _ hv' _ hw' (pure_read par s pv)
      (pure_read par s pw) p.χ₁ p.χ₂ p.ψ p.sep p.compact p.radial p.unit)

/-- A version of the two limit choices in Xi.periodicFunctional_of_leaves
which permits every converging rectangle. -/
theorem limit_pair (B : Built s.S (E.G s) (E.o s) (P.limit s))
    (words : SeparatedWords P E) (mass : MassZero X) (null : NullInP X)
    (energy : P.VacuumEnergyZero) (hq : StrictMono q) (he : StrictMono e)
    (cv : Converges X s q e) :
    ∃ ω ν : Word (P.limit s).T.L → ℂ, IsLimit0 X s q e ω ∧ IsLimitP X s q e ν := by
  obtain ⟨ν,hν⟩ := exists_nu B.onto cv fun l₁ l₂ v f hv hd =>
    iterLim_of_tiny (null s q e (energy s) hq he cv l₁ l₂ v f hv hd) (cv.words _ hd).choose_spec
  have a := limitA words s B hq he cv.wordsA
  refine ⟨omegaOf (kernelOf (E.G s) (P.limit s) B.onto),ν,?_,hν⟩
  intro l hl
  have h := ((mass s l hl).sub hq he).add (tiny_of_iterLim (a l hl))
  simpa only [sub_add_sub_cancel] using h

theorem paired_iff (l : LatticeFacts P E) (cl : ClosedLeaves) (ch : Chosen P E)
    (words : SeparatedWords P E) (mass : MassZero X)
    (fr : ShortDistanceFrame freeM P) (energy : P.VacuumEnergyZero)
    (leaves : PeriodicLimits X) (par : OneMap.ParityOfLabels P) :
    Paired X ↔ NullInP X ∧ PeriodicDerivative X E ∧ SameExpansion X := by
  constructor
  · intro h
    have joint : Joint X := by
      intro s
      obtain ⟨t,a,_⟩ := h s
      exact ⟨t,a⟩
    obtain ⟨null,der⟩ := of_joint l cl ch words mass fr energy leaves joint
    refine ⟨null,der,?_⟩
    intro s q e ω ν _ _ hq he hω hν
    obtain ⟨H⟩ := chart l cl ch words mass fr energy leaves s
    obtain ⟨t,ts,exp⟩ := h s
    obtain ⟨u,v,hu,hv,cv⟩ := refine_words leaves energy s hq he
    obtain ⟨r,hp,hr,hf⟩ := exp _ _ (hq.comp hu) (he.comp hv) cv
    have lim := further (limits hω hν) hu hv
    exact ⟨r,hp,hr,(scales_iff (built l cl ch s) H par ts.1 (hq.comp hu) (he.comp hv)
      cv lim hp hr).mp hf⟩
  · rintro ⟨null,der,same⟩ s
    obtain ⟨H⟩ := chart l cl ch words mass fr energy leaves s
    choose t ht using H.calibrate
    refine ⟨t,necessity l cl ch words mass fr energy leaves null der s t ht,?_⟩
    intro q e hq he cv
    have B := built l cl ch s
    obtain ⟨ω,ν,hω,hν⟩ := limit_pair B words mass null energy hq he cv
    obtain ⟨r,hp,hr,hf⟩ := same s q e ω ν (energy s) B.onto hq he hω hν
    exact ⟨r,hp,hr,(scales_iff B H par ht hq he cv (limits hω hν) hp hr).mpr hf⟩

#print axioms SectorGap.Fit.scales_iff
#print axioms SectorGap.Fit.limit_pair
#print axioms SectorGap.Fit.paired_iff
end SectorGap.Fit
