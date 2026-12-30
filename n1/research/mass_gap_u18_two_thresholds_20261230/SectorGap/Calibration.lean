import LatticeDag.PlusName
import LatticeDag.XiPair

/-!
# Reading the same square on the two lattices

This refines the argument of LatticeDag.Xi.xi_of_lower (#1952).
Keep the coefficient, both limits and the strict uniform lower bound.
Neither the same finite-volume centering on A and P nor convergence
of the periodic pair along the unrefined trajectory is needed.
-/

noncomputable section
open scoped Topology
open GoT LatticeGap LatticeGap.Xi LatticeDag LatticeDag.Xi MeasureTheory Filter

namespace SectorGap

variable {P : Programme} {X : Auxiliary P}

/-- The actual vacuum integral and undivided two-insertion integral.
No absolute values or changes to the centering are made. -/
def partition (X : Auxiliary P) (i N : ℕ) : ℝ :=
  (Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re

def inserted (X : Auxiliary P) (i N : ℕ) : ℝ := (pairInt X i N).re

theorem ratio (X : Auxiliary P) (i N : ℕ) :
    X.pair i N X.f X.g = ((inserted X i N / partition X i N : ℝ) : ℂ) := by
  have d : (partition X i N : ℂ) = Magnetic.vacuum (X.size N) (P.tr.β i N) 0 :=
    Complex.ext rfl (by simp [vacuum_real])
  have n : (inserted X i N : ℂ) = pairInt X i N :=
    Complex.ext rfl (by simp [pairInt_real])
  rw [Complex.ofReal_div,n,d]
  rfl

/-- The two fixed profiles witness the same quantitative margin at
finite cutoff as well as in the limit. -/
def Margin (X : Auxiliary P) (δ : ℝ) : Prop :=
  ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ (∫ x, X.f x) = (u:ℂ) ∧ (∫ x, X.g x) = (v:ℂ) ∧
    ∀ᶠ i in atTop, ∀ᶠ N in atTop, 0 < partition X i N ∧
      δ * (u * v) * partition X i N ≤ inserted X i N

/-- One refinement for the whole set of pairs on both lattices. -/
def PairRead (X : Auxiliary P) (s : Selection P.R) (η : ℂ) : Prop :=
  ∃ q e : ℕ → ℕ, StrictMono q ∧ StrictMono e ∧
    ∀ f g : Test, SepP X.d [f,g] →
      IterLim (fun i N => X.pair (s.p (q i)) (s.c (e N)) f g)
        (η * (∫ x, f x) * ∫ x, g x)

/-- A single name, normalization and margin for every admissible
selection. Within each selection the ring square need not be assumed
unique. Both limits below hold for every witness to the relation. -/
structure FixedPlus (X : Auxiliary P) (b : ℂ) (V : Label) (δ : ℝ) : Prop where
  nz : b ≠ 0
  exactName : PlusExact X V
  read : ∀ s : Selection P.R, (P.limit s).read V = b • (P.limit s).T.φ
  mass : MassZero X
  pos : 0 < δ
  margin : Margin X δ
  law : ∀ s : Selection P.R, EnergyZero (P.limit s).T →
    ∀ S ξ, RingAt (P.limit s).T S ξ → δ ≤ (b^2 * ξ).re ∧
      ∃ q e : ℕ → ℕ, StrictMono q ∧ StrictMono e ∧
      (∀ f g : Test, TimeOrdered ![f,g] →
        IterLim (fun i N => corrA P.R (s.p (q i)) (s.c (e N)) [(V,f),(V,g)])
          (b^2 * ξ * (∫ x, f x) * ∫ x, g x)) ∧
      (∀ f g : Test, SepP X.d [f,g] →
        IterLim (fun i N => X.pair (s.p (q i)) (s.c (e N)) f g)
          (b^2 * ξ * (∫ x, f x) * ∫ x, g x))

/-- Division by the scalar of the name is independent of the limiting
theory. Compare LatticeDag.Xi.phiIsPlus_of_name. -/
theorem common_name {n : FieldNodes.Names} (named : FieldNodes.Named P n)
    (name : PlusName n) (r : OneMap.PlusClause X) :
    ∃ (b : ℂ) (V : Label), b ≠ 0 ∧ PlusExact X V ∧ ∀ s : Selection P.R,
      (P.limit s).read V = b • (P.limit s).T.φ := by
  obtain ⟨a,ha,e⟩ := name
  obtain ⟨c,hc,V,hV,x⟩ := r
  have eq : V = (c * a⁻¹) • n.φ := by
    apply Subtype.ext
    rw [Submodule.coe_smul,e,hV,smul_smul,mul_assoc,inv_mul_cancel₀ ha,mul_one]
  exact ⟨c * a⁻¹,V,mul_ne_zero hc (inv_ne_zero ha),x,
    fun s => by rw [eq,map_smul,(named s).φ]⟩

theorem lower_re {F : ℕ → ℕ → ℂ} {z : ℂ} {c : ℝ} (h : IterLim F z)
    (e : ∀ᶠ i in atTop, ∀ᶠ N in atTop, c ≤ (F i N).re) : c ≤ z.re := by
  obtain ⟨w,u,v⟩ := h
  apply ge_of_tendsto ((Complex.continuous_re.tendsto _).comp v)
  filter_upwards [u,e] with i a b
  exact ge_of_tendsto ((Complex.continuous_re.tendsto _).comp a) b

theorem real_integral (f : Test) (p : ∀ x, 0 ≤ (f x).re ∧ (f x).im = 0)
    (nf : (∫ x, f x) ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ (∫ x, f x) = (r : ℂ) := by
  let r := ∫ x, (f x).re
  have z : ∫ x, (f x).im = 0 := by simp [fun x => (p x).2]
  have eq : (∫ x, f x) = (r : ℂ) := by
    apply Complex.ext
    · exact (integral_re f.integrable).symm
    · rw [Complex.ofReal_im]
      exact (integral_im f.integrable).symm.trans z
  have nn : 0 ≤ r := integral_nonneg fun x => (p x).1
  exact ⟨r,nn.lt_of_ne (fun e => nf (by rw [eq,← e,Complex.ofReal_zero])),eq⟩

theorem pair_scale {T : Theory} {dom : List Test → Prop} {ω : Word T.L → ℂ}
    (h : Rules T dom ω) {f g : Test} (s : dom [f,g]) {ξ b : ℂ} {V : T.L}
    (e : V = b • T.φ)
    (v : ω [(T.φ,f),(T.φ,g)] = ξ * (∫ x, f x) * ∫ x, g x) :
    ω [(V,f),(V,g)] = b^2 * ξ * (∫ x, f x) * ∫ x, g x := by
  rw [e]
  have a := h.smul [] [(b • T.φ,g)] T.φ b f s
  have c := h.smul [(T.φ,f)] [] T.φ b g s
  simp only [List.nil_append,List.singleton_append] at a c
  rw [a,c,v]
  ring

set_option maxHeartbeats 800000 in
/-- The quantitative version of the nonzero argument. -/
theorem calibrate {n : FieldNodes.Names} (named : FieldNodes.Named P n)
    (name : PlusName n) (renorm : OneMap.PlusClause X) (mass : MassZero X)
    (tie : P.Tie) (clauses : ∀ s, EnergyZero (P.limit s).T →
      LabelClauses (P.limit s).T ∧ Operators (P.limit s).T)
    (u15 : TwistedPair X) (u16 : PeriodicFunctionalTiny X) (u17 : AuxiliaryTransfer)
    (sym : EuclideanSymmetry P) (two : TwoPointIsXi) :
    ∃ b V δ, FixedPlus X b V δ := by
  obtain ⟨b,V,nz,x,read⟩ := common_name named name renorm
  obtain ⟨u,hu,eu⟩ := real_integral X.f X.f_nonneg X.f_int
  obtain ⟨v,hv,ev⟩ := real_integral X.g X.g_nonneg X.g_int
  obtain ⟨c,hc,low⟩ := pairLower_of_leaves u15
  refine ⟨b,V,c / (u * v),nz,x,read,mass,div_pos hc (mul_pos hu hv),?_,?_⟩
  · refine ⟨u,v,hu,hv,eu,ev,?_⟩
    obtain ⟨_,_,vac⟩ := u15
    filter_upwards [low,vac] with i hi hi'
    filter_upwards [hi,hi'] with N hN hN'
    refine ⟨hN'.1,?_⟩
    rw [ratio,Complex.ofReal_re] at hN
    rw [div_mul_cancel₀ _ (mul_pos hu hv).ne']
    exact (le_div_iff₀ hN'.1).mp hN
  intro s e₀ S ξ hS
  obtain ⟨hl,ho⟩ := clauses s e₀
  obtain ⟨q,e,ω,ν,r,hq,he,hω,hν,rules,per,r₀,rlim,common⟩ := u16 s e₀
  obtain ⟨ch,hch⟩ := sym s e₀
  have vac := hch q e ω hq he hω
  have a := two _ hl ho ω (euclideanOf tie s hq he hω) vac.centered S ξ hS
  have t := u17 _ hl ho ω ν ch X.d r X.d_pos r₀ rlim vac rules per common ξ a
  have p (f g : Test) (sep : SepP X.d [f,g]) :
      IterLim (fun i N => X.pair (s.p (q i)) (s.c (e N)) f g)
        (b^2 * ξ * (∫ x, f x) * ∫ x, g x) := by
    have h := hν [(V,f),(V,g)] sep
    have z := pair_scale rules sep (read s) (t f g sep)
    simpa only [List.map_cons,List.map_nil,z,← pair_of_exact x] using h
  refine ⟨?_,q,e,hq,he,?_,p⟩
  · have r₁ := lower_re (c := c) (p X.f X.g X.sep)
      (((s.hp.comp hq).tendsto_atTop.eventually low).mono fun _ h =>
        (s.hc.comp he).tendsto_atTop.eventually h)
    rw [eu,ev,Complex.mul_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_re,
      Complex.ofReal_im,Complex.ofReal_im,mul_zero,mul_zero,sub_zero,sub_zero,mul_assoc] at r₁
    exact (div_le_iff₀ (mul_pos hu hv)).mpr r₁
  intro f g ord
  have sep : SepA [f,g] := by simpa using TimeOrdered.sepA ord
  have h := hω [(V,f),(V,g)] sep
  have z := pair_scale vac.rules sep (read s) (a f g ord)
  simpa only [List.map_cons,List.map_nil,z] using h

variable {b : ℂ} {V : Label} {δ : ℝ}

theorem FixedPlus.nonzero (k : FixedPlus X b V δ) : P.XiNonzero := by
  rintro s e S ξ h rfl
  have a := k.pos.trans_le (k.law s e S 0 h).1
  simpa using a

theorem FixedPlus.periodic (k : FixedPlus X b V δ) (s : Selection P.R)
    (e : EnergyZero (P.limit s).T) {S ξ} (h : RingAt (P.limit s).T S ξ) :
    PairRead X s (b^2 * ξ) := by
  obtain ⟨q,r,hq,hr,_,p⟩ := (k.law s e S ξ h).2
  exact ⟨q,r,hq,hr,p⟩

end SectorGap

#print axioms SectorGap.ratio
#print axioms SectorGap.common_name
#print axioms SectorGap.pair_scale
#print axioms SectorGap.calibrate
#print axioms SectorGap.FixedPlus.nonzero
#print axioms SectorGap.FixedPlus.periodic
