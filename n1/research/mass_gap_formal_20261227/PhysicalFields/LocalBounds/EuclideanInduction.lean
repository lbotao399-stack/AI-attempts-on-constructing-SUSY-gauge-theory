import LocalBounds.EuclideanUnit
/-! A fixed profile identity valid eventually for each test
holds for a generated test family as well. The cutoff index may
depend on the test family. No uniformity over test functions is used. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

def Compose.euGenerator (k : ℕ) (g : euAnnulus) (w : List euIndex) : euFamilies :=
  ⟨euString k g.val w,eu_string_mem k g.property w⟩

theorem Compose.eu_family_induction (C : euFamilies → Prop)
    (zero : C 0) (gen : ∀ k g w, C (euGenerator k g w))
    (add : ∀ a b, C a → C b → C (a+b))
    (smul : ∀ c : ℂ, ∀ a, C a → C (c • a)) (h : euFamilies) : C h := by
  obtain ⟨v,hv⟩ := h
  unfold euFamilies at hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨k,g,w,hg,rfl⟩ := hv
    exact gen k ⟨g,hg⟩ w
  | zero => exact zero
  | add x y hx hy a b => exact add ⟨x,hx⟩ ⟨y,hy⟩ a b
  | smul c x hx a => exact smul c ⟨x,hx⟩ a

theorem Compose.eu_eventual (X : ℕ → euAnnulus →ₗ[ℂ] ℂ)
    (event : ∀ g, ∀ᶠ n in atTop, X n g = 0) (h : euFamilies) :
    ∀ᶠ n in atTop, X n (euProfile n h) = 0 := by
  induction h using eu_family_induction with
  | zero => simp
  | gen k g w =>
    obtain ⟨f,c,hf,e⟩ := eu_string_shape k g.property w
    filter_upwards [event ⟨f,hf⟩] with n hn
    have eq : euProfile n (euGenerator k g w) = c n • (⟨f,hf⟩ : euAnnulus) :=
      Subtype.ext (e n)
    rw [eq,map_smul,hn,smul_zero]
  | add x y a b =>
    filter_upwards [a,b] with n hx hy
    rw [map_add,map_add,hx,hy,zero_add]
  | smul c x a =>
    filter_upwards [a] with n hx
    rw [map_smul,map_smul,hx,smul_zero]

#print axioms XuGap.Compose.eu_family_induction
#print axioms XuGap.Compose.eu_eventual
end XuGap
