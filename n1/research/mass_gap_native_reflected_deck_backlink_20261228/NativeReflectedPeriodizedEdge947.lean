import XuGap.NativeReflectedDeck947
import XuGap.NativeReflectedPath947
namespace XuGap.NativeReflectedPeriodizedEdge947
noncomputable section
open XuGap.NativeReflectedGrid947 XuGap.NativeReflectedDeck947
open XuGap.NativeReflectedBandVector947 XuGap.NativeReflectedPath947
open XuGap.ActualMagneticSignedPaths XuGap.NativeSmoothBandRealDenom947
open XuGap.NativePTransitions947

/-- The actual finite edge acts on the representative field, not
a falsely periodic lift: endpoint deck Γ is multiplied at the
transport input after the lifted backwards fundamental link. -/
def periodizedBackLink (n:ℕ) (B:Alias→Step→U) (x:Grid n) (a:Step):U:=
  B (representative x) a*gamma (deck n (representative x+stepVector a))

theorem reflected_endpoint_gamma (n:ℕ) (x:Grid n) (a:Step):
    gamma (deck n (representative x+stepVector a))=
      gamma (deck n (representative (rGrid x)+stepVector (reflStep a))):=by
  have he(i:Fin 4) (hi:i≠2):
      (representative (rGrid x)+stepVector (reflStep a)) i=
        (representative x+stepVector a) i:=by
    rw [Pi.add_apply,Pi.add_apply,representative_nonaxis x i hi,reflStep_vector]
    simp [reflAlias,hi]
  unfold gamma deck
  rw [he 0 (by decide),he 1 (by decide)]

/-- Exact finite periodized reflection for actual original twisted
lifted fundamental backtransport. The premises are the actual
native frame covariance and the true reflected signed link law
from NativeReflectedLiftConjugacy947. The representative shift's
Γ is exactly identity because only axis2 was flipped. -/
theorem periodizedBackLink_reflect (n:ℕ) [NeZero n]
    (B BR:Alias→Step→U)
    (hR:∀ z a,BR z a=B (reflAlias z) (reflStep a))
    (hDeck:∀ z k a,B (z+(n:ℤ) • k) a=gamma k*B z a*(gamma k)⁻¹)
    (x:Grid n) (a:Step):
    periodizedBackLink n BR x a=periodizedBackLink n B (rGrid x) (reflStep a):=by
  unfold periodizedBackLink
  rw [hR,reflected_representative_lift,hDeck,reflected_representative_gamma]
  simp only [one_mul,inv_one,mul_one]
  rw [reflected_endpoint_gamma]

end
end XuGap.NativeReflectedPeriodizedEdge947
#print axioms XuGap.NativeReflectedPeriodizedEdge947.reflected_endpoint_gamma
#print axioms XuGap.NativeReflectedPeriodizedEdge947.periodizedBackLink_reflect
