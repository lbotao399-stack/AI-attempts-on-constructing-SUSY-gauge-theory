import OrderedDerivatives

noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators ComplexConjugate
open MeasureTheory Filter Topology Module Submodule
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 (Config Op SU2 Mat2 advance fundamental colorBasis)
open XuGap.ActualNativeStationaryRows (RowTerm)
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
open XuGap.ActualNativeStationaryGraph (stationaryWeight)
open XuGap.ActualNativePhysicalSignDefect (nativeRate)
open XuGap.ActualMagneticGraphProjector (graphC)
open XuGap.ActualStationaryHistoryProvider948 (OriginalHistory)
open XuGap.ActualStationaryCountableNative948 (NativeRows)
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 5000
open scoped Matrix.L2OpNorm
open XuGap.ActualU1AdjointAlgebraU01 (fund_one adjoint_one adMatrix)
open XuGap.ActualNativeTorusWeight (Site)
open XuGap.ActualMagneticSignedPaths (Step)
open XuGap.ActualMagneticPathTransport (displacement)
open XuGap.NativePTransitions947 (diagonalU diagonalU_zero)
open XuGap.NativePSU2947 (diagonalU_SU)

/-!
## A real SU(2) curve for every assignment of the three link components
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {g h : ℝ → SU2} {X Y : Mat2}

variable {U : ℝ → Config n} {B : LinkValues n}

variable {k : ℕ}
variable {T : FullIndex n → FullIndex n → Λ → OrderedRow n k}

def offMotion (z : ℂ) (t : ℝ) := special (cayley (t*z)) (cayley_SU _)
def phaseMotion (c : ℝ) (t : ℝ) := special (diagonalU (t*c)) (diagonalU_SU _)

theorem off_motion (z : ℂ) :
    AtUnit (offMotion z) !![0,2*z;-2*conj z,0] := by
  constructor
  · simp only [offMotion,Complex.ofReal_zero,zero_mul]
    exact Subtype.ext (Subtype.ext (congrArg Units.val cayley_zero))
  have h : HasDerivAt (fun t : ℝ => (t:ℂ)*z) z 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).ofReal_comp.mul_const z)
  exact cayley_derivative h (by simp)

theorem phase_motion (c : ℝ) :
    AtUnit (phaseMotion c) !![Complex.I*c,0;0,-Complex.I*c] := by
  constructor
  · simp only [phaseMotion,zero_mul]
    exact Subtype.ext (Subtype.ext (congrArg Units.val diagonalU_zero))
  have h : HasDerivAt (fun t : ℝ => t*c) c 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).mul_const c
  exact rotation_derivative h (by simp)

def linkDirection (x : Fin 3 → ℝ) (t : ℝ) :=
  offMotion (((x 1:ℂ)+Complex.I*x 0)/2) t * phaseMotion (x 2) t

theorem link_direction (x : Fin 3 → ℝ) :
    ∃ X, AtUnit (linkDirection x) X ∧ ∀ j, colorRate j X = (x j:ℂ) := by
  refine ⟨_,(off_motion (((x 1:ℂ)+Complex.I*x 0)/2)).mul (phase_motion (x 2)),?_⟩
  intro j
  fin_cases j <;> simp [colorRate,matrixEntry] <;> ring
end

/-!
## Site gauge changes along arbitrary real link directions
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {g h : ℝ → SU2} {X Y : Mat2}

variable {U : ℝ → Config n} {B : LinkValues n}

variable {k : ℕ}
variable {T : FullIndex n → FullIndex n → Λ → OrderedRow n k}

abbrev RealLinks (n : ℕ) := Site n → Fin 4 → Fin 3 → ℝ
abbrev SiteAngles (n : ℕ) := Site n → Fin 3 → ℝ

def realLinks (B : RealLinks n) : LinkValues n := fun x i j => B x i j

def realAngles (φ : SiteAngles n) : Site n → Fin 3 → ℂ := fun x j => φ x j

def realMotion (B : RealLinks n) (t : ℝ) : Config n :=
  fun p => linkDirection (B (neutralSite n p.1) p.2) t

theorem real_motion (B : RealLinks n) : LinkMotion (realMotion B) (realLinks B) :=
  fun x i => link_direction (B (neutralSite n x) i)

def siteTurn (φ : SiteAngles n) (t : ℝ) (U : Config n) : Config n :=
  fun p => linkDirection (φ (neutralSite n p.1)) t * U p *
    (linkDirection (φ (neutralSite n (advance p.1 p.2))) t)⁻¹

theorem LinkMotion.turn (h : LinkMotion U B) (φ : SiteAngles n) :
    LinkMotion (fun t => siteTurn φ t (U t)) (linkGauge B (realAngles φ)) := by
  intro x i
  obtain ⟨X,a,g⟩ := h x i
  obtain ⟨Y,b,p⟩ := link_direction (φ (neutralSite n x))
  obtain ⟨Z,c,q⟩ := link_direction (φ (neutralSite n (advance x i)))
  refine ⟨_,(b.mul a).mul c.inverse,?_⟩
  intro j
  simp only [map_add,map_neg,p,q,g,linkGauge,realAngles,←shifted_site]
  simp only [neighbor,if_true]
  abel
end

/-!
## The true endpoint rotation tends to the identity on the full color-spin space
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {g h : ℝ → SU2} {X Y : Mat2}

variable {U : ℝ → Config n} {B : LinkValues n}

variable {k : ℕ}
variable {T : FullIndex n → FullIndex n → Λ → OrderedRow n k}

abbrev SlotMatrix (n : ℕ) := Matrix (FullIndex n) (FullIndex n) ℂ

def siteFrame (φ : SiteAngles n) (t : ℝ) : SlotMatrix n :=
  fun i v => if i.1 = v.1 ∧ i.2.2 = v.2.2 then
    adMatrix (linkDirection (φ i.1) t) i.2.1 v.2.1 else 0

omit [NeZero n] in
theorem slot_limit {F : ℝ → SlotMatrix n} {G : SlotMatrix n}
    (h : ∀ i v, Tendsto (fun t => F t i v) (𝓝[≠] 0) (𝓝 (G i v))) :
    Tendsto F (𝓝[≠] 0) (𝓝 G) :=
  tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (h i)

omit [NeZero n] in
theorem slot_apply {F : ℝ → SlotMatrix n} {G : SlotMatrix n}
    (h : Tendsto F (𝓝[≠] 0) (𝓝 G)) (i v : FullIndex n) :
    Tendsto (fun t => F t i v) (𝓝[≠] 0) (𝓝 (G i v)) :=
  tendsto_pi_nhds.mp (tendsto_pi_nhds.mp h i) v

omit [NeZero n] in
theorem site_frame (φ : SiteAngles n) :
    Tendsto (siteFrame φ) (𝓝[≠] 0) (𝓝 1) := by
  apply slot_limit
  rintro ⟨x,i,k⟩ ⟨y,j,l⟩
  obtain ⟨X,q,_⟩ := link_direction (φ x)
  by_cases h : x = y ∧ k = l
  · rcases h with ⟨rfl,rfl⟩
    simpa [siteFrame,Matrix.one_apply] using q.transport i j
  have a : ¬(x=y ∧ i=j ∧ k=l) := fun u => h ⟨u.1,u.2.2⟩
  simp [siteFrame,Matrix.one_apply,h,a,tendsto_const_nhds]
end

/-!
## Use the leading limit of the same covariant residual before expanding the axial rows
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {g h : ℝ → SU2} {X Y : Mat2}

variable {U : ℝ → Config n} {B : LinkValues n}

variable {k : ℕ}
variable {T : FullIndex n → FullIndex n → Λ → OrderedRow n k}

variable {H : FullIndex n → FullIndex n → Λ → LinkJet n k}

def leadingResidual (R : Config n → SlotMatrix n)
    (H : FullIndex n → FullIndex n → Λ → LinkJet n k) :=
  ∀ U B, LinkMotion U B → Tendsto (fun t : ℝ => (t:ℂ)⁻¹^k • R (U t))
    (𝓝[≠] 0) (𝓝 (linkPolynomial H B))

def residualGauge (R : Config n → SlotMatrix n) :=
  ∀ (A : RealLinks n) (φ : SiteAngles n), ∀ᶠ t : ℝ in 𝓝[≠] 0,
    R (siteTurn φ t (realMotion A t)) =
      siteFrame φ t * R (realMotion A t) * (siteFrame φ t)ᴴ

def realBlind (H : FullIndex n → FullIndex n → Λ → LinkJet n k) :=
  ∀ (A : RealLinks n) (φ : SiteAngles n),
    linkPolynomial H (linkGauge (realLinks A) (realAngles φ)) = linkPolynomial H (realLinks A)

theorem leadingResidual.real {R : Config n → SlotMatrix n}
    (h : leadingResidual R H) (r : residualGauge R) : realBlind H := by
  intro A φ
  have x := h _ _ (real_motion A)
  have y := h _ _ ((real_motion A).turn φ)
  have u := site_frame φ
  have v := (u.mul x).mul u.star
  rw [one_mul,star_one,mul_one] at v
  apply tendsto_nhds_unique y
  apply v.congr'
  filter_upwards [r A φ] with t w
  simp only [w,Matrix.mul_smul,Matrix.smul_mul]
  rfl
end

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.off_motion
#print axioms XuGap.MagneticGrid.phase_motion
#print axioms XuGap.MagneticGrid.link_direction
#print axioms XuGap.MagneticGrid.real_motion
#print axioms XuGap.MagneticGrid.LinkMotion.turn
#print axioms XuGap.MagneticGrid.slot_limit
#print axioms XuGap.MagneticGrid.slot_apply
#print axioms XuGap.MagneticGrid.site_frame
#print axioms XuGap.MagneticGrid.leadingResidual.real
