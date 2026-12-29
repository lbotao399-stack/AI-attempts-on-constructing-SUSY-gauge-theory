import RegisteredHistory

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

/-!
## Differentiate the genuine SU(2) product and inverse at identity
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {g h : ℝ → SU2} {X Y : Mat2}

structure AtUnit (g : ℝ → SU2) (X : Mat2) : Prop where
  start : g 0 = 1
  gradient : HasDerivAt (fun t => fundamental (g t)) X 0

theorem AtUnit.one : AtUnit (fun _ => 1) 0 :=
  ⟨rfl,hasDerivAt_const _ _⟩

theorem AtUnit.mul (p : AtUnit g X) (q : AtUnit h Y) :
    AtUnit (fun t => g t * h t) (X+Y) := by
  have d := p.gradient.mul q.gradient
  rw [p.start,q.start,fund_one,mul_one,one_mul] at d
  exact ⟨by rw [p.start,q.start,mul_one],d⟩

theorem AtUnit.star_grad (p : AtUnit g X) : AtUnit (fun t => (g t)⁻¹) (star X) :=
  ⟨by rw [p.start,inv_one],p.gradient.star⟩

theorem AtUnit.skew (p : AtUnit g X) : star X = -X := by
  have h := (p.mul p.star_grad).gradient
  simp only [mul_inv_cancel] at h
  exact eq_neg_of_add_eq_zero_right (h.unique (hasDerivAt_const _ _))

theorem AtUnit.inverse (p : AtUnit g X) : AtUnit (fun t => (g t)⁻¹) (-X) :=
  p.skew ▸ p.star_grad

theorem AtUnit.conjugate (p : AtUnit g X) (q : AtUnit h Y) :
    AtUnit (fun t => g t * h t * (g t)⁻¹) Y := by
  simpa only [show X+Y+-X=Y by abel] using (p.mul q).mul p.inverse
end

/-!
## The original three Lie coordinates applied to the fundamental derivative
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {A : Config n} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {g h : ℝ → SU2} {X Y : Mat2}

def matrixEntry (i j : Fin 2) : Mat2 →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)

def colorRate : Fin 3 → Mat2 →L[ℝ] ℂ :=
  ![Complex.ofRealCLM.comp (Complex.imCLM.comp (matrixEntry 0 1)),
    Complex.ofRealCLM.comp (Complex.reCLM.comp (matrixEntry 0 1)),
    Complex.ofRealCLM.comp (Complex.imCLM.comp (matrixEntry 0 0))]

theorem colorRate_exact (g : SU2) (j : Fin 3) :
    colorRate j (fundamental g) = (lieSlot g j:ℂ) := by
  fin_cases j <;> rfl

theorem colorRate_zero (j : Fin 3) : (lieSlot 1 j:ℂ) = 0 := by
  fin_cases j <;> simp [lieSlot,fund_one]

theorem AtUnit.color (p : AtUnit g X) (j : Fin 3) :
    HasDerivAt (fun t => (lieSlot (g t) j:ℂ)) (colorRate j X) 0 := by
  simpa only [Function.comp_def,colorRate_exact] using
    (colorRate j).hasFDerivAt.comp_hasDerivAt 0 p.gradient

theorem AtUnit.slope (p : AtUnit g X) (j : Fin 3) :
    Tendsto (fun t : ℝ => (t:ℂ)⁻¹ * (lieSlot (g t) j:ℂ)) (𝓝[≠] 0) (𝓝 (colorRate j X)) := by
  simpa only [zero_add,p.start,colorRate_zero,sub_zero,Complex.real_smul,Complex.ofReal_inv] using
    (p.color j).tendsto_slope_zero
end

/-!
## Ordered path products on the periodic coefficient chart
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {g h : ℝ → SU2} {X Y : Mat2}

abbrev OffsetSite := XuGap.ActualFiniteSU2OverlapU01.Site
variable {U : ℝ → Config n} {B : LinkValues n}

def LinkMotion (U : ℝ → Config n) (B : LinkValues n) :=
  ∀ x i, ∃ X, AtUnit (fun t => U t (x,i)) X ∧
    ∀ j, colorRate j X = B (neutralSite n x) i j

def periodicPath (A : Config n) : List Step → OffsetSite n → SU2
  | [],_ => 1
  | s::p,x => carry A x s * periodicPath A p (neighbor x s)

theorem shifted_site (x : OffsetSite n) (s : Step) :
    neutralSite n (neighbor x s) = positionStep (neutralSite n x) s :=
  (shift_neighbor x s).symm

theorem LinkMotion.edge (h : LinkMotion U B) (x : OffsetSite n) (s : Step) :
    ∃ X, AtUnit (fun t => carry (U t) x s) X ∧
      ∀ j, colorRate j X = signedForm B j (neutralSite n x) s := by
  rcases s with ⟨i,_|_⟩
  · obtain ⟨X,v,w⟩ := h (retreat x i) i
    refine ⟨-X,v.inverse,fun j => ?_⟩
    rw [map_neg,w,show retreat x i = neighbor x (i,false) from rfl,shifted_site]
    rfl
  exact h x i

theorem LinkMotion.path (h : LinkMotion U B) (x : OffsetSite n) (p : List Step) :
    ∃ X, AtUnit (fun t => periodicPath (U t) p x) X ∧
      ∀ j, colorRate j X = formPath B j (neutralSite n x) p := by
  induction p generalizing x with
  | nil => exact ⟨0,AtUnit.one,fun j => map_zero _⟩
  | cons s p e =>
    obtain ⟨X,v,w⟩ := h.edge x s
    obtain ⟨Y,q,r⟩ := e (neighbor x s)
    exact ⟨X+Y,v.mul q,fun j => by rw [map_add,w,r,shifted_site,formPath]⟩
end

/-!
## Both ordinary and full-period leading readings include the complete conjugation
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {g h : ℝ → SU2} {X Y : Mat2}

variable {U : ℝ → Config n} {B : LinkValues n}

def periodicSquare (A : Config n) (x : OffsetSite n) (i k : Fin 4) : SU2 :=
  A (x,i) * A (advance x i,k) * (A (advance x k,i))⁻¹ * (A (x,k))⁻¹

def LoopSlot.periodic (A : Config n) : LoopSlot n → ℂ
  | .localSquare x p i k _ j =>
    let g := periodicPath A p x
    ↑(lieSlot (g * periodicSquare A (endSite p x) i k * g⁻¹) j)
  | .winding x p s j =>
    let g := periodicPath A p x
    ↑(lieSlot (g * periodicPath A (List.replicate n s) (endSite p x) * g⁻¹) j)

theorem LinkMotion.square (h : LinkMotion U B) (x : OffsetSite n) (i k : Fin 4) :
    ∃ X, AtUnit (fun t => periodicSquare (U t) x i k) X ∧
      ∀ j, colorRate j X = formSquare B j (neutralSite n x) i k := by
  obtain ⟨X,a,p⟩ := h x i
  obtain ⟨Y,b,q⟩ := h (advance x i) k
  obtain ⟨Z,c,r⟩ := h (advance x k) i
  obtain ⟨W,d,s⟩ := h x k
  refine ⟨_,((a.mul b).mul c.inverse).mul d.inverse,fun j => ?_⟩
  simp only [map_add,map_neg,p,q,r,s,formSquare,←shifted_site]
  simp only [neighbor,if_true]
  abel

theorem LinkMotion.loop (h : LinkMotion U B) (p : LoopSlot n) :
    Tendsto (fun t : ℝ => (t:ℂ)⁻¹ * p.periodic (U t)) (𝓝[≠] 0) (𝓝 (p.principal B)) := by
  cases p with
  | localSquare x p i k e j =>
    obtain ⟨X,a,_⟩ := h.path x p
    obtain ⟨Y,b,q⟩ := h.square (endSite p x) i k
    rw [LoopSlot.principal,LoopSlot.site,←q]
    exact (a.conjugate b).slope j
  | winding x p s j =>
    obtain ⟨X,a,_⟩ := h.path x p
    obtain ⟨Y,b,q⟩ := h.path (endSite p x) (List.replicate n s)
    rw [LoopSlot.principal,LoopSlot.site,←q]
    exact (a.conjugate b).slope j
end

/-!
## A uniform bound independent of all paths used for conjugation
-/
section
variable {n : ℕ} [NeZero n] {s : Selection} {a M : ℝ}
variable {Λ Hist : Type*} {r : OriginalHistory Hist} {w : Hist}

variable {g h : ℝ → SU2} {X Y : Mat2}

variable {U : ℝ → Config n} {B : LinkValues n}

theorem AtUnit.chord (h : AtUnit g X) :
    Tendsto (fun t : ℝ => ‖(t:ℂ)⁻¹‖ * ‖fundamental (g t)-1‖) (𝓝[≠] 0) (𝓝 ‖X‖) := by
  simpa only [zero_add,h.start,fund_one,norm_smul,norm_inv,Complex.norm_real] using
    h.gradient.tendsto_slope_zero.norm

theorem finite_chords {ι : Type} [Finite ι] (f : ι → ℝ → SU2)
    (e : ∀ i, ∃ X, AtUnit (f i) X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ i, ∀ u : SU2, ∀ j : Fin 3,
      ‖(t:ℂ)⁻¹ * (lieSlot (u * f i t * u⁻¹) j:ℂ)‖ ≤ C := by
  choose X h using e
  obtain ⟨M,b⟩ := Finite.exists_le (fun i => ‖X i‖+1)
  refine ⟨max 0 M,le_max_left _ _,Filter.eventually_all.mpr fun i => ?_⟩
  filter_upwards [(h i).chord.eventually_le_const (lt_add_one _)] with t v
  intro u j
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (based_chord _ _ j) (norm_nonneg _)).trans
    (v.trans ((b i).trans (le_max_right _ _)))

theorem LinkMotion.bound (h : LinkMotion U B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝[≠] 0, ∀ p : LoopSlot n, ‖(t:ℂ)⁻¹ * p.periodic (U t)‖ ≤ C := by
  obtain ⟨C,u,e⟩ := finite_chords (fun z : OffsetSite n × Fin 4 × Fin 4 =>
    fun t => periodicSquare (U t) z.1 z.2.1 z.2.2) (fun z =>
      (h.square z.1 z.2.1 z.2.2).imp (fun _ b => b.1))
  obtain ⟨D,v,f⟩ := finite_chords (fun z : OffsetSite n × Step =>
    fun t => periodicPath (U t) (List.replicate n z.2) z.1) (fun z =>
      (h.path z.1 (List.replicate n z.2)).imp (fun _ b => b.1))
  refine ⟨max C D,le_max_of_le_left u,?_⟩
  filter_upwards [e,f] with t a b
  intro p
  cases p with
  | localSquare x r i k e j =>
    exact le_max_of_le_left (a (endSite r x,i,k) (periodicPath (U t) r x) j)
  | winding x r s j =>
    exact le_max_of_le_right (b (endSite r x,s) (periodicPath (U t) r x) j)
end

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.AtUnit.one
#print axioms XuGap.MagneticGrid.AtUnit.mul
#print axioms XuGap.MagneticGrid.AtUnit.star_grad
#print axioms XuGap.MagneticGrid.AtUnit.skew
#print axioms XuGap.MagneticGrid.AtUnit.inverse
#print axioms XuGap.MagneticGrid.AtUnit.conjugate
#print axioms XuGap.MagneticGrid.colorRate_exact
#print axioms XuGap.MagneticGrid.colorRate_zero
#print axioms XuGap.MagneticGrid.AtUnit.color
#print axioms XuGap.MagneticGrid.AtUnit.slope
#print axioms XuGap.MagneticGrid.shifted_site
#print axioms XuGap.MagneticGrid.LinkMotion.edge
#print axioms XuGap.MagneticGrid.LinkMotion.path
#print axioms XuGap.MagneticGrid.LinkMotion.square
#print axioms XuGap.MagneticGrid.LinkMotion.loop
#print axioms XuGap.MagneticGrid.AtUnit.chord
#print axioms XuGap.MagneticGrid.finite_chords
#print axioms XuGap.MagneticGrid.LinkMotion.bound
