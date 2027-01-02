# Minimal literal finite heat congruence leaf
Status: source candidate, not yet executed in Lean. No formal gate/score change.

The leaf imports only Paper.Symmetry, Paper.Grassmann and Paper.Target; all
three direct .olean imports and Paper.Step02/Paper.Pfaffian were present in
the assembled #1639 project when this leaf was prepared. It uses actual
literal lattice operators, not a different generic overlap representation.
The explicit scalar compatibility condition is imposed only on the actual
finite real spectrum; for t(x)=tanh(T|x|), B(x)=t(x)^(-1/2), it follows
on the nonzero spectrum for T>0. The source's Step02 regularity theorem
supplies the Wilson regulator band, not a physical mass gap. The leaf
does not claim formal discharge of the spectral-band-to-nonzero step.

The actual target exterior numerator identity is undivided (also valid at
zeros). In particular, the determinant factor is on the transformed
Berezin numerator, and each original ordered source is substituted with B
in the same order. It cannot be removed from the Haar integral as a
constant. See ACTUAL_TUNED_HEAT_EXACT_LOCAL_CONGRUENCE.md for the genuine
thermal scalar and affine real-mass correction, which are not formalized
in this small leaf. No physical partition positivity or fitted trajectory
claimed. Replay must use a separately allocated CPU slot; no replay was
launched during shared native compilation.
