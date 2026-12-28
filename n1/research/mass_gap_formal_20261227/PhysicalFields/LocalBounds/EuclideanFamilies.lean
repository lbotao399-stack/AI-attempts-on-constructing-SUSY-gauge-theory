import LocalBounds.EuclideanOperators
/-! The test families are finite sums of differentiated fixed
profiles with at most one inverse radius before differentiation.
Commuting a coordinate past a derivative stays in this class.
No arbitrary sequence of radius-dependent probes is included. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

def Compose.euString (k : ℕ) (g : euTest) : List euIndex → euSequence
  | [] => euSeed k g
  | i :: w => euDiff i (euString k g w)

def Compose.euFamilies : Submodule ℂ euSequence :=
  Submodule.span ℂ {h | ∃ (k : ℕ) (g : euTest) (w : List euIndex),
    g ∈ euAnnulus ∧ h = euString k g w}

theorem Compose.eu_string_mem (k : ℕ) {g : euTest} (hg : g ∈ euAnnulus)
    (w : List euIndex) : euString k g w ∈ euFamilies :=
  Submodule.subset_span ⟨k,g,w,hg,rfl⟩

theorem Compose.eu_string_shape (k : ℕ) {g : euTest} (hg : g ∈ euAnnulus)
    (w : List euIndex) :
    ∃ (f : euTest) (c : ℕ → ℂ), f ∈ euAnnulus ∧ ∀ n, euString k g w n = c n • f := by
  induction w with
  | nil => exact ⟨g,fun n => (euRadius n:ℂ)^k * (euRadius n:ℂ)⁻¹,hg,fun n => rfl⟩
  | cons i w ih =>
    obtain ⟨f,c,hf,e⟩ := ih
    refine ⟨euPartial i f,fun n => (euRadius n:ℂ)⁻¹ * c n,eu_partial_annulus i hf,?_⟩
    intro n
    rw [euString,eu_diff_value,e,map_smul,smul_smul]

theorem Compose.eu_family_annulus {h : euSequence} (a : h ∈ euFamilies) (n : ℕ) :
    h n ∈ euAnnulus := by
  unfold euFamilies at a
  induction a using Submodule.span_induction with
  | mem h e =>
    obtain ⟨k,g,w,hg,rfl⟩ := e
    obtain ⟨f,c,hf,d⟩ := eu_string_shape k hg w
    rw [d]
    exact euAnnulus.smul_mem _ hf
  | zero => exact euAnnulus.zero_mem
  | add _ _ _ _ ha hb => exact euAnnulus.add_mem ha hb
  | smul c _ _ ha => exact euAnnulus.smul_mem c ha

theorem Compose.eu_family_op (L : Module.End ℂ euSequence)
    (d : ∀ k g w, g ∈ euAnnulus → L (euString k g w) ∈ euFamilies)
    {h : euSequence} (a : h ∈ euFamilies) : L h ∈ euFamilies := by
  unfold euFamilies at a
  induction a using Submodule.span_induction with
  | mem h e =>
    obtain ⟨k,g,w,hg,rfl⟩ := e
    exact d k g w hg
  | zero => rw [map_zero]; exact euFamilies.zero_mem
  | add _ _ _ _ ha hb => rw [map_add]; exact euFamilies.add_mem ha hb
  | smul c _ _ ha => rw [map_smul]; exact euFamilies.smul_mem c ha

theorem Compose.eu_diff_mem (i : euIndex) {h : euSequence} (a : h ∈ euFamilies) :
    euDiff i h ∈ euFamilies :=
  eu_family_op _ (fun k _ w hg => eu_string_mem k hg (i::w)) a

theorem Compose.eu_times_mem (j : euIndex) {h : euSequence} (a : h ∈ euFamilies) :
    euTimes j h ∈ euFamilies := by
  refine eu_family_op _ ?_ a
  intro k g w hg
  induction w with
  | nil =>
    rw [euString,eu_times_seed]
    exact eu_string_mem (k+1) (eu_annulus_mul _ hg) []
  | cons i w ih =>
    rw [euString,eq_sub_iff_add_eq.mpr (eu_diff_times i j (euString k g w)).symm]
    apply euFamilies.sub_mem (eu_diff_mem i ih)
    split
    · exact eu_string_mem k hg w
    · exact euFamilies.zero_mem

#print axioms XuGap.Compose.eu_string_mem
#print axioms XuGap.Compose.eu_string_shape
#print axioms XuGap.Compose.eu_family_annulus
#print axioms XuGap.Compose.eu_family_op
#print axioms XuGap.Compose.eu_diff_mem
#print axioms XuGap.Compose.eu_times_mem
end XuGap
