# The sign at the time boundary

Time translations that cross a full period change each
fermionic slot by a minus sign. A product of blocks also changes
order when the cut of the time circle is moved. Both effects
matter for odd blocks.

## Finite identity

Let $\tau$ send every free generator to its negative. For the
Berezin functional $B_M$ the exact identity is

$$
 B_M(X\,\tau(Y))=B_M(YX).
$$

First [slide a single slot](Slide.lean) across a homogeneous
monomial. For an even monomial both Berezin integrals vanish by
odd parity. For an odd monomial anticommutation **under the
integral** gives the required sign. Span induction extends the
identity to any left factor. [Free algebra induction](Twist.lean)
on the right factor handles arbitrary products and sums. In
particular individual blocks need not have definite parity. No
commutation law in the free algebra is assumed.

## Translating the two blocks

For a lattice of side $n$ and time displacement $d$, adding $n$
leaves the site and the periodic link configuration unchanged,
and [increments the wrap count by one](Turns.lean). The two
substitutions of the observables then differ by $\tau$.
Applying translation invariance at $d$ and the trace identity
gives [one orientation](Seam.lean) and [its reverse](Mirror.lean).

For physical side $L$ let $H=L/2$. When $H$ is a lattice step
multiple and all supports before and after transport lie inside
the box, the second orientation reads

$$
 \langle T_{-H}U\,T_H V\rangle = \langle VU\rangle .
$$

The other orientation uses $T_H U$ and $T_{-H}V$.
[The product calculation](Moves.lean) tracks the mean subtraction,
the ordered insertion and the translation of the test separately.
This is an equality at finite cutoff. It needs no positivity
assumption.

With $F$ a fixed word and $\Theta$ the time reflection of an
ordered product, take $U=T_sF$ and $V=T_{-s}\Theta F$. This
[folds the last diagonal entry](Fold.lean) into a reversed pair at
distance $H-s$ from the seam,

$$
 \langle \Theta(T_s F)\, T_s F\rangle
   =\langle T_{-(H-s)}F\, T_{H-s}\Theta F\rangle .
$$

At the endpoint used in [the bound](endpoints.md), $H-s$ stays
in a fixed compact interval even as the physical volume grows.
