import OsForm
import OsQuotient

/-!
# Sending a finite combination along a map of words
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {W : Type} (K : W → W → ℂ)

def push (A : W → W) : Module.End ℂ (W →₀ ℂ) := Finsupp.lmapDomain ℂ ℂ A

theorem push_atom (A : W → W) (w : W) : push A (atom w) = atom (A w) := by
  rw [push,atom,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
  rfl

theorem push_id (u : W →₀ ℂ) : push id u = u := by
  have e : push (id : W → W) = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro a c
    rw [push,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
    rfl
  rw [e]
  rfl

theorem push_comp (A B : W → W) (u : W →₀ ℂ) :
    push A (push B u) = push (A ∘ B) u := by
  have e : (push A).comp (push B) = push (A ∘ B) := by
    apply Finsupp.lhom_ext
    intro a c
    simp only [LinearMap.comp_apply,push,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
    rfl
  exact LinearMap.congr_fun e _

theorem moving (A B : W → W) (u v : W →₀ ℂ) :
    form K (push A u) (push B v) = form (fun i j => K (A i) (B j)) u v := by
  induction u using generate with
  | zero => simp [form]
  | add u v i j => rw [map_add,add_left,add_left,i,j]
  | scale c u i => rw [map_smul,smul_left,smul_left,i]
  | single a =>
    induction v using generate with
    | zero => simp [form]
    | add u v i j => rw [map_add,add_right,add_right,i,j]
    | scale c v i => rw [map_smul,smul_right,smul_right,i]
    | single b => rw [push_atom,push_atom,on_atoms,on_atoms]

theorem moving_right (B : W → W) (u v : W →₀ ℂ) :
    form K u (push B v) = form (fun i j => K i (B j)) u v := by
  simpa only [push_id,id_eq] using moving K id B u v

#print axioms OsReflection.push
#print axioms OsReflection.push_atom
#print axioms OsReflection.push_id
#print axioms OsReflection.push_comp
#print axioms OsReflection.moving
#print axioms OsReflection.moving_right
end OsReflection
