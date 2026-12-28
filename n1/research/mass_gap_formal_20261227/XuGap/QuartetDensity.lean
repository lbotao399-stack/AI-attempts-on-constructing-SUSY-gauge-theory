import XuGap.ExactProfileMass

/-!
# A polynomial density for the pure four-mode sector

Count ordered, distinct plus lines, including different colours at
one site. This is an auxiliary diagnostic. Separated physical tests
never use a coincident term. No spectral projector is chosen measurably.
-/

noncomputable section
open Matrix Module Finset
namespace XuGap

variable {n : ℕ} [NeZero n] {D K : CBlock (FullSlot n)}

def pureQuartet (D : CBlock (FullSlot n)) : Prop :=
  finrank ℂ (LinearMap.ker D.mulVecLin) = 4 ∧
  ∀ v, D *ᵥ v = 0 → spinGrade n *ᵥ v = v

theorem pureQuartet.projection (hd : pureQuartet D) : ∃ K, plusKernel D K := by
  obtain ⟨E,e⟩ := modeFrame_exists hd.1
  exact ⟨_,e.kernel hd.2⟩

def distinctMark (D : CBlock (FullSlot n)) (p q : MajoranaPairs n) :=
  if p = q then (0:ℝ) else (centeredPairPf D p q).re

def twoSiteMark (D : CBlock (FullSlot n)) (x y : BoxSite n) : ℝ :=
  ∑ a, ∑ b, distinctMark D (plusLabel x a) (plusLabel y b)

def fourDensity (D : CBlock (FullSlot n)) : ℝ := (∑ x, ∑ y, twoSiteMark D x y) / 2

theorem distinctMark_continuous (p q : MajoranaPairs n) :
    Continuous (fun D : CBlock (FullSlot n) => distinctMark D p q) := by
  by_cases hp : p = q
  · simp only [distinctMark,if_pos hp]
    exact continuous_const
  simp only [distinctMark,if_neg hp]
  exact Complex.continuous_re.comp (pairPf_continuous p q)

theorem twoSiteMark_continuous (x y : BoxSite n) :
    Continuous (fun D : CBlock (FullSlot n) => twoSiteMark D x y) :=
  continuous_finset_sum _ fun _ _ => continuous_finset_sum _ fun _ _ =>
    distinctMark_continuous _ _

theorem fourDensity_continuous : Continuous (fourDensity (n := n)) :=
  (continuous_finset_sum _ fun _ _ => continuous_finset_sum _ fun _ _ =>
    twoSiteMark_continuous _ _).div_const _

theorem twoSiteMark_apart (D : CBlock (FullSlot n)) {x y : BoxSite n} (hxy : x ≠ y) :
    twoSiteMark D x y = (sitePairPf D x y).re := by
  simp [twoSiteMark,distinctMark, sitePairPf,Complex.re_sum,plusLabel,hxy]

theorem plusKernel.minor_self (k : plusKernel D K) (h : chargedOverlap D)
    (p : MajoranaPairs n) : lineMinor K p p = 0 := by
  have he : lineOverlap K p p = lineMass K p * lineMass K p := by
    have hd := congrArg (fun A : CBlock (Fin 2) => A 0 0) (k.block_norm h p p)
    rw [k.diagonal h p] at hd
    simp [Matrix.smul_mul,Matrix.mul_smul,smul_smul] at hd
    exact Complex.ofReal_injective (by rw [Complex.ofReal_mul]; exact hd.symm)
  rw [lineMinor,pairMinor,he,sub_self]

theorem plusKernel.two_site (k : plusKernel D K) (h : chargedOverlap D) (hn : Even n)
    (hd : finrank ℂ (LinearMap.ker D.mulVecLin) = 4) (x y : BoxSite n) :
    twoSiteMark D x y = siteMinor K x y * reducedPf D K := by
  simp only [twoSiteMark, siteMinor_sum, sum_mul]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases he : plusLabel x a = plusLabel y b
  · rw [distinctMark,if_pos he,he,k.minor_self h,zero_mul]
  rw [distinctMark,if_neg he]
  exact k.line_response h hn hd ⟨he,rfl,rfl⟩

theorem plusKernel.density_eq (k : plusKernel D K) (h : chargedOverlap D) (hn : Even n)
    (hd : finrank ℂ (LinearMap.ker D.mulVecLin) = 4) :
    fourDensity D = reducedPf D K := by
  simp only [fourDensity,k.two_site h hn hd, ← sum_mul,
    k.site_minor_row h hd,k.site_total h hd]
  ring

end XuGap

#print axioms XuGap.pureQuartet.projection
#print axioms XuGap.distinctMark_continuous
#print axioms XuGap.twoSiteMark_continuous
#print axioms XuGap.fourDensity_continuous
#print axioms XuGap.twoSiteMark_apart
#print axioms XuGap.plusKernel.minor_self
#print axioms XuGap.plusKernel.two_site
#print axioms XuGap.plusKernel.density_eq
