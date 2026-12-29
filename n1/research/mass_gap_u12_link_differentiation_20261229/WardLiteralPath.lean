import XuGap.WardCarriedOps
import XuGap.WardLiteral

/-!
# A literal odd multiplier and the follower it differentiates
-/

noncomputable section
open scoped Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.OriginalMeasure.Occupied
namespace XuGap.Measured

def Travels {n : ℕ} [NeZero n] (R : LinkRotation n) (x : Config n → Bra (Slot n)) : Prop :=
  ∃ dx, Carried R x dx

section
variable {n : ℕ} [NeZero n] {R : LinkRotation n}
    {x y : Config n → Bra (Slot n)} {g : Config n → Test (Slot n)}

theorem Travels.one (R : LinkRotation n) : Travels R (fun _ => 1) :=
  ⟨_,carried_one R⟩

theorem Travels.prepend (hx : Travels R x) (hg : TestPath R g) :
    Travels R (fun U => gen (g U) * x U) := by
  obtain ⟨_,h⟩ := hx
  exact ⟨_,h.prepend hg⟩

theorem Travels.multiply (hx : Travels R x) (hy : Travels R y) :
    Travels R (fun U => x U * y U) := by
  obtain ⟨_,h⟩ := hx
  obtain ⟨_,k⟩ := hy
  exact ⟨_,h.multiply k⟩

theorem Travels.minus (hx : Travels R x) (hy : Travels R y) :
    Travels R (fun U => x U - y U) := by
  obtain ⟨_,h⟩ := hx
  obtain ⟨_,k⟩ := hy
  exact ⟨_,h.minus k⟩

theorem Travels.dirac_word (hx : Travels R x) (hg : TestPath R g) :
    Travels R (fun U => dirac U (g U) (x U)) := by
  obtain ⟨_,h⟩ := hx
  exact h.dirac_path hg

end

variable {r : XuGap.ActualU1FiniteRegulator} {R : LinkRotation r.geometry.n}
    {x : Word r} {g : SourceRow r} {p : List (SourceRow r)}

theorem Travels.prefix (hx : Travels R x) (hp : ∀ f ∈ p, TestPath R f) :
    Travels R (withPrefix p x) := by
  induction p with
  | nil =>
    change Travels R (fun U => letters (atLinks [] U) * x U)
    simpa only [atLinks,List.map_nil,letters,List.prod_nil,one_mul] using hx
  | cons f l ih =>
    change Travels R (fun U => letters (atLinks (f :: l) U) * x U)
    simp only [links_cons,letters_cons,mul_assoc]
    exact (ih (fun v hv => hp v (List.mem_cons_of_mem _ hv))).prepend (hp f (by simp))

theorem Travels.literal_word (hx : Travels R x) (hp : ∀ f ∈ p, TestPath R f)
    (hg : TestPath R g) : Travels R (literal p x g) := by
  have h := (Travels.one R).prefix hp
  change Travels R (fun U => letters (atLinks p U) * 1) at h
  simp only [mul_one] at h
  exact (h.dirac_word hg).multiply hx

theorem Travels.follower_word (hx : Travels R x) (hp : ∀ f ∈ p, TestPath R f)
    (hg : TestPath R g) : Travels R (follower p x g) := by
  have ht := (hx.prepend hg.dirac).minus (hx.dirac_word hg)
  simp only [dirac_apply,sub_sub_cancel] at ht
  exact ht.prefix hp

#print axioms XuGap.Measured.Travels
#print axioms XuGap.Measured.Travels.one
#print axioms XuGap.Measured.Travels.prepend
#print axioms XuGap.Measured.Travels.multiply
#print axioms XuGap.Measured.Travels.minus
#print axioms XuGap.Measured.Travels.dirac_word
#print axioms XuGap.Measured.Travels.prefix
#print axioms XuGap.Measured.Travels.literal_word
#print axioms XuGap.Measured.Travels.follower_word

end XuGap.Measured
