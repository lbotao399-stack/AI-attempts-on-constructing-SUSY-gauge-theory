import Recon.Proof.Assemble
import Recon.Proof.KAK

/-- The node `Assemble`. -/
theorem Recon.assemble : Recon.Assemble := Recon.assemble_of Recon.kak

example : Recon.Assemble := Recon.assemble
