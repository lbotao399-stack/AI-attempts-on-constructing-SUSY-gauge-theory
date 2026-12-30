# `LorentzFixed`

A vector that is invariant under translations is invariant under the Lorentz group. So every vacuum of the mixture is Lorentz invariant.
Proved: `Recon.lorentzFixed` (`Recon/Proof/LorentzFixed.lean`).

It is split in `Recon/Stmt/Fixed.lean`, composed in `Recon/Compose/Fixed.lean`. Let `u` be invariant under translations. For fields with supports ordered in the
right wedge, the matrix element `⟨u, φ(h₁) … φ(hₙ) Ω⟩` with boosted supports continues in the boost parameter `t` to the strip `0 ≤ Im t ≤ π` (`WedgeKernels`,
`StripWord`, `StripTurned`). At `Im t = π` the boost is the reflection `(x⁰, x³) ↦ (-x⁰, -x³)`, and locality reverses the order of the fields (`ReverseOrder`). The
two orders give two strips that fit to one bounded function with period `2πi` up to a sign, so it does not depend on `t` (`StripFacts`). Hence `u` and
the boosted `u` have the same matrix elements with these words, which are enough (`WedgeTotal`), and the boosts generate the group as a normal subgroup (`BoostNormal`).

The bound on the strip does not come from a growth estimate: the one that is available, `exp(C e^{|Re t|})`, is the critical case of the theorem of Phragmén and
Lindelöf, which fails there. It comes from `⟨u, q(s + t)⟩ = ⟨U(-s) u, q(t)⟩`, which holds for real `t`, hence in the strip.
