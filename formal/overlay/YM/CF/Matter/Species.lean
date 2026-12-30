import YM.CF.Matter.Rep

/-! # The matter species

There is one species, the adjoint. It is a subtype of `Bool` because the modules for free
fields and currents carry a label for each of two species; here only the first one occurs. -/
set_option autoImplicit false
namespace YM.CF.SU
abbrev Species := {b : Bool // b = true}
abbrev adjoint : Species := ⟨true,rfl⟩
instance : Unique Species := ⟨⟨adjoint⟩,fun ⟨_,h⟩ => Subtype.ext h⟩
end YM.CF.SU
