import XuGap.NativeReflectedGrid947
import XuGap.NativeReflectedLiftConjugacy947
namespace XuGap.NativeReflectedDeck947
noncomputable section
open scoped BigOperators
open XuGap.NativeReflectedGrid947 XuGap.NativeReflectedBandVector947
open XuGap.NativeSmoothBandRealDenom947
open XuGap.NativePTransitions947 XuGap.NativeReflectedP947 XuGap.NativeReflectedLiftConjugacy947

def representative {n:ℕ} (x:Grid n):Alias:=fun i=>((x i).val:ℤ)
def deck (n:ℕ) (z:Alias):Shift:=fun i=>z i/(n:ℤ)

theorem reduce_representative {n:ℕ} [NeZero n] (x:Grid n):reduce (representative x)=x:=by
  funext i
  simp [reduce,representative,ZMod.natCast_zmod_val]

/-- Exact native lifted site decomposition by the actual finite
periodic representative and integer deck shift. -/
theorem lifted_decomposition (n:ℕ) [NeZero n] (z:Alias):
    z=representative (reduce (n:=n) z)+(n:ℤ) • deck n z:=by
  funext i
  change z i=((z i:ZMod n).val:ℤ)+(n:ℤ)*(z i/(n:ℤ))
  rw [ZMod.val_intCast]
  exact (Int.emod_add_ediv (z i) (n:ℤ)).symm

theorem deck_reflect_nonaxis (n:ℕ) (z:Alias) (i:Fin 4) (hi:i≠2):
    deck n (reflAlias z) i=deck n z i:=by simp [deck,reflAlias,hi]

theorem deck_gamma_reflect (n:ℕ) (z:Alias):
    gamma (deck n (reflAlias z))=gamma (deck n z):=by
  unfold gamma
  rw [deck_reflect_nonaxis n z 0 (by decide),deck_reflect_nonaxis n z 1 (by decide)]

theorem representative_nonaxis {n:ℕ} (x:Grid n) (i:Fin 4) (hi:i≠2):
    representative (rGrid x) i=representative x i:=by simp [representative,rGrid,hi]

theorem deck_representative_zero {n:ℕ} [NeZero n] (x:Grid n):deck n (representative x)=0:=by
  funext i
  change ((x i).val:ℤ)/(n:ℤ)=0
  apply Int.ediv_eq_zero_of_lt
  · positivity
  · exact_mod_cast (x i).val_lt

theorem reflected_representative_gamma {n:ℕ} [NeZero n] (x:Grid n):
    gamma (deck n (reflAlias (representative x)))=1:=by
  rw [deck_gamma_reflect,deck_representative_zero]
  simp [gamma]

/-- True integer reflected representative's physical lift differs
only by a deck integer whose actual Γ is identity. No half-open
coordinate reflection of a step field is used. -/
theorem reflected_representative_lift {n:ℕ} [NeZero n] (x:Grid n):
    reflAlias (representative x)=representative (rGrid x)+
      (n:ℤ) • deck n (reflAlias (representative x)):=by
  have h:=lifted_decomposition n (reflAlias (representative x))
  rw [reduce_reflect,reduce_representative] at h
  exact h

end
end XuGap.NativeReflectedDeck947
#print axioms XuGap.NativeReflectedDeck947.reduce_representative
#print axioms XuGap.NativeReflectedDeck947.lifted_decomposition
#print axioms XuGap.NativeReflectedDeck947.deck_reflect_nonaxis
#print axioms XuGap.NativeReflectedDeck947.deck_gamma_reflect
#print axioms XuGap.NativeReflectedDeck947.representative_nonaxis
#print axioms XuGap.NativeReflectedDeck947.deck_representative_zero
#print axioms XuGap.NativeReflectedDeck947.reflected_representative_gamma
#print axioms XuGap.NativeReflectedDeck947.reflected_representative_lift
