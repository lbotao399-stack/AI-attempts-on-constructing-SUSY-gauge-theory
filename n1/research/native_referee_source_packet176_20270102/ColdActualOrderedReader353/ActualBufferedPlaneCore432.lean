import YM.CF.Nacre.Rail
namespace YM.CF.Buffered
open Lattice Scroll Nacre
def plane (i : Axis) (s : ℤ) : Shape := ⟨Signed.mirror i, s • step i⟩
end YM.CF.Buffered
