# The angular test used by the displacement identity

[Statement](README.md) · [Angular measurements](OBSERVED.md) · [Reproduction](REPLAY.md)

[The general theorem](LocalBounds/MarkedGap.lean#L24) and [its compact-test variant](LocalBounds/MarkedGap.lean#L63) use the same fields, transfer bands and spectral measure as the earlier formulation. They require one specified angular projection per frame. The projection may involve many angular modes of the original distribution.

## What is measured

Fix a spatial unit direction $w$. The [shared inputs](LocalBounds/MarkedLines.lean#L49) include one separating family $P$, one finite-part prescription and two measured offset columns $T_0,T_1$. For each admissible spin frame $z$ the [ray data](LocalBounds/MarkedRead.lean#L46) include a projected angular primitive $H_0$. Use the physical transposes $J,Q$ of the derivative and the supercharge on spectator indices. At an index $j$ and a log radius $t$, [the displacement reading](LocalBounds/MarkedFit.lean#L39) is

$$
z_1 T_0(Jj,t)+z_2 T_1(Jj,t)+H_0(Qj,t).
$$

Finite-dimensional local fits for these three terms imply such a fit for the sum. The measured error on the unit band must still hold for this particular sum. The bound on the shift of the physical product is a separate short-distance requirement.

[The comparison with the previous ray data](LocalBounds/MarkedRead.lean#L77) evaluates the earlier angular formula on the actual normalized lift. The two columns are unchanged. [A one-dimensional test model](LocalBounds/MarkedAngular.lean) realizes this projected equation with a matrix coordinate on $\mathrm{SU}(2)$ of zero Haar mean and marked value one. [The angular argument](LocalBounds/MarkedMotion.lean) uses this model only after projection.

## Which rotations suffice

The [mean and scalar comparisons](LocalBounds/CompactComparison.lean#L33) are required on $\mathrm{SU}(2)$ and on nonzero angles accumulating at zero about a single axis. Each comparison may use its own such set. [Unitary diagonalization](LocalBounds/RotationEigen.lean) applied to $g^*g$ gives [a rotation, a real diagonal boost and a rotation](LocalBounds/SpinCartan.lean). The [common complex parameter](LocalBounds/ComplexColumn.lean) in the three spin slots then recovers [the full action](LocalBounds/CompactAction.lean) from the compact tests. For the angular primitive, [the lifted test](LocalBounds/LiftedAngle.lean#L19) gives weight two at real rapidity and even parity at $2\pi i$. These continuations act on finite field orbits. They do not extend the Hilbert-space inner product holomorphically.

## What remains conditional

[The reduction](LocalBounds/MarkedLines.lean#L84) supplies the earlier Euclidean-shell hypothesis. It retains the finite-part chiral relation, the common mean, the measured Ward and flux identities on the shrinking annuli, and the band errors. It uses the two basis readings of $N$ on the unit band and the same radial expansion of $M$ across positive integer bands. It also retains the physical spectrum, locality, stress normalization, cyclicity, field matching and nonzero vacuum root in the main theorem. No H1 or U1 score changes.
