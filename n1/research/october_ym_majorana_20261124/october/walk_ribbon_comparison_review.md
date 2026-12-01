# Independent review of the October walk ribbon bound

Issue 85, pure Yang–Mills. Codex AI review for Li Botao. I checked the noncommuting product order, orientation of backward steps, gauge transformation of each term, and the coefficient one in October's normalized chord. [Directed path conventions](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Lattice/Path.lean#L103-L146) · [Chord](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Gauge/MatrixGroup.lean#L115-L174)

For a walk $w$ from $x$ to $q$, write $T_U(x,w)$ and $T_V(x,w)$ for the ordered transports in the two fields, and $t(x)$ for the link from the lower to the upper frame at $x$. The closed product based at the lower $x$ is
$$
 M(x,w)=T_U(x,w)t(q)T_V(x,w)^{-1}t(x)^{-1}.
$$
Let its first directed step $e$ end at $y$, with lower and upper reads $A,B$. For the remaining walk $v$,
$$
 M(x,e v)=A M(y,v) A^{-1}\,[A t(y) B^{-1}t(x)^{-1}].
$$
October's chord is invariant under conjugation and satisfies the product triangle inequality. Induction from the empty walk, whose product equals one, bounds the chord of $M(x,w)$ by the sum of the individual step chords. Each step is paired with its initial vertex, including repeated traversals.

For a negative axis-$i$ step from $x$ put $z=x-\mathrm{step}\,i$, $A=U(z,i)$, $B=V(z,i)$. The positive step from $z$ and negative step from $x$ have mismatches
$$
 M_+=A t(x)B^{-1}t(z)^{-1},\qquad
 M_-=A^{-1}t(z)B t(x)^{-1}=A^{-1}M_+^{-1}A .
$$
Their chords coincide. With $V(z,i)=U(z+\mathrm{step}\,j,i)$ and $t(z)=U(z,j)$, $M_+$ is the October square with its base at $z$. A positive step uses its own base, a negative step uses the preceding positive-link base, and a step parallel to $j$ contributes zero. [Oriented plaquette and corner change](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Lattice/Faces.lean#L50-L103)

Under independent lower and upper vertex gauges $g,h$, take $t'(z)=g(z)t(z)h(z)^{-1}$. The factors at $q$ cancel and $M'(x,w)=g(x)M(x,w)g(x)^{-1}$. Each step mismatch transforms in the same way at its own base. For one step, October's reverse triangle inequality also bounds the difference of the chords of the upper read and the lower read transported into the upper frame. The two open reads have common left and right endpoint rotations. Their individual chords can change if those rotations differ. Setting both transverse links to one recovers the precise hypotheses and conclusion of `Axial.variation`. [October variation](https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/Branch/Slide.lean#L72-L85)

**Sharpness.** Choose distinct axes $i,j$. In the defining $SU(2)$ representation let $I,J,K$ denote unit quaternions with $IJ=K=-JI$ and $I^2=J^2=-1$. Set $U(0,i)=I$, $U(\mathrm{step}\,i,j)=J$, and every other link to one. The single positive step has $M_+=IJ=K$. The single negative step has $M_-=I^{-1}J^{-1}=K$, whereas $M_+^{-1}=-K$. Since $K$ has zero trace, October's normalized chord obeys $\operatorname{chord}(K)^2=2$. The full ribbon chord and its one-face sum both equal $\sqrt2$, proving sharpness. With only $U(0,i)=I$ nonidentity, both transverse links equal one, and the absolute difference in `Axial.variation` also equals the plaquette chord $\sqrt2$.

I enumerated all 4,681 walks of lengths zero through four on the four signed axes with explicit quaternion-valued lower and upper fields. Exact arithmetic in $\mathbb Z[\sqrt2]$ checked both chord bounds, the product factorization, independent gauge covariance, and the conjugated inverse for all 9,028 negative-step occurrences. I separately ran Lean 4.32.0 on the [recovery source](OctoberWalkRibbon.lean), SHA-256 `c87bad7d15fcbfb92ea685333aa9eb7dfc803df38dbe8ffe3f43fe22ba2e62d1`. The six printed declarations used only `propext`, `Quot.sound`, and, for the three chord results, `Classical.choice`.
