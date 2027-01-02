import ActualSameTagMassTemplate
import ActualSameTagCred
import ActualEvenFilmPhaseSplit
import YM.CF.Song.Rise
/-! Source draft. No native replay or target receipt. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Haro.Charged
open Function Filter Metric Fir Lattice Laurent Next.Free Bloch Finset Lat Stationary Rush Cube Scroll SU Drapes Fir Peaks Dial Paige Brace Vault Fock Tulip Font Spire Nacre Ember Pec
open Tap Hake Urn Yaw Levier Proa Rill Branch Laic Skye Precision Jet Scree
open YM.CF.Haro YM.CF.Tap.Charged
open scoped BigOperators Classical Matrix
variable {n:Side}

/-- Only zero in the finite actual signed centered lift can wrap to zero. -/
lemma porch_zero {z:Cover}(hz:z∈porchY n)(hw:wrap n z=0):z=0:=by
  obtain ⟨⟨x,s⟩,_,rfl⟩:=mem_image.mp hz
  have h:s.act x=0:=by rw [←wrap_signed,wrap_lift] at hw; exact hw
  have hx:x=0:=s.act_injective (by simpa using h)
  subst x
  simp [Lattice.lift,ZMod.valMinAbs_zero,Signed.act]
lemma port_zero : portY (0:Site n)={0}:=by
  ext z
  constructor
  · intro hz
    obtain ⟨hp,hw⟩:=mem_filter.mp hz
    exact mem_singleton.mpr (porch_zero hp hw)
  · intro hz
    rw [mem_singleton] at hz
    subst z
    apply mem_filter.mpr
    refine ⟨mem_image.mpr ⟨(0,1),mem_univ _,?_⟩,by simp⟩
    simp [Lattice.lift,ZMod.valMinAbs_zero]

/-- Recover the exact Fourier constant of a genuine same-site block on
the AP variables, with the original porch multiplicity. -/
lemma hero_onsite (F:Op (Single n))(J:Pal)
    (h:∀ x:Site n,matPH F 0 x=if x=0 then J else 0)
    (p:Momentum):heroP F p=J:=by
  unfold heroP
  have hp:(0:Cover)∈porchY n:=(mem_filter.mp (show (0:Cover)∈portY (0:Site n) from by rw [port_zero];simp)).1
  rw [sum_eq_single_of_mem 0 hp]
  · unfold loft tapH
    rw [if_pos hp,map_zero,port_zero,card_singleton,h,if_pos rfl]
    simp [Laurent.mode_zero,Rush.wind,Rush.periods,Rush.natural]
  · intro z hz hn
    have hw:wrap n z≠0:=fun hw=>hn (porch_zero hz hw)
    unfold loft tapH
    rw [if_pos hz,h,if_neg hw]
    simp

/-- Canonical short owner read on the actual full bank. -/
def rawMassSymbol (P:RG.BudgetPoint)(L:ℕ)(F:RegBudget n)(b:Bool) :
    Momentum→Pal := heroP (sameStackC F (Py.treeΘ P L) b)

def canonicalMassRead (P:RG.BudgetPoint)(L j:ℕ)(M:Male)(q:ℝ)(F:RegBudget n):ℝ :=
    massRead j M q (rawMassSymbol P L F true) (rawMassSymbol P L F false)

/-- Exact receiver of the local mass bank once its actual singleton owner
sum is registered in the original site ordering (proved mathematically
in ACTUAL_CANONICAL_MASS_BANK_READ.md). -/
lemma canonicalMassTemplate (P:RG.BudgetPoint)(L j:ℕ)(M:Male)(q:ℝ)
    (h:∀ b x,matPH (sameStackC (@massBank n) (Py.treeΘ P L) b) 0 x=
      if x=0 then (if b then 1 else -1)•pairOnFiber else 0)
    (h0:massRead j M q (fun _=>pairOnFiber) (fun _=>-pairOnFiber)=1):
    canonicalMassRead P L j M q (@massBank n)=1:=by
  unfold canonicalMassRead rawMassSymbol
  have ht:heroP (sameStackC (@massBank n) (Py.treeΘ P L) true)=fun _=>pairOnFiber:=by
    funext p
    apply hero_onsite
    simpa using h true
  have hf:heroP (sameStackC (@massBank n) (Py.treeΘ P L) false)=fun _=>-pairOnFiber:=by
    funext p
    apply hero_onsite
    simpa using h false
  rw [ht,hf]
  exact h0
end YM.CF.Haro.Charged
