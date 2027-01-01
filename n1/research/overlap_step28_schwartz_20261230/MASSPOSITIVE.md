# Strict positivity of the massless Pfaffian in a common neighborhood

[Relative determinant](RELATIVE.md) · [Logarithmic coefficients](MASSLESSJET.md) · [Growing periods](GROWING.md) · [Verification](VERIFY.md)

There is a single $\delta>0$ such that, for every positive period,
every physical gauge field $V$ satisfying

$$
 d(V)^2=\sum_{x,i}\|V_{xi}-I\|^2 < \delta
$$

is regular and has strictly positive massless Pfaffian at **every**
choice of antiperiodic cut. Here each link uses the operator norm in
the two-dimensional representation. [`ComplexLink.positive` and
`pf_positive`](ChargeLimit/TurnPositive.lean) apply to the actual
`Paper.gluinoIntegral` and its real part in the integrated formulas.
The threshold controls a total squared distance. It does not establish
the same conclusion for a fixed supremum norm ball as the volume grows.

## A uniform analytic family

For a real angular field $A$, let $L^2=\sum_{a,i,x} A_{aix}^2$.
There is also a common $r>0$ with the following property.
[`Domain.disk` and `Domain.physical`](ChargeLimit/TurnFamily.lean)
give a holomorphic function $F$ with $F(0)=1$, $0<|F(z)|\le e$
on $L|z|<r$. On the real interval it is precisely

$$
 F(t)=\left(\frac{P(\mathrm{Tree.lift}(A,t))}{P(1)}\right)^2,\qquad
 P(V)=\Re\,\mathrm{gluinoIntegral}(\mathrm{cut},V,0,0)>0.
$$

This is a normalized statement. It is compatible with exponential
suppression of the unnormalized massless factor at large volume.

## Proof path

1. [Continue the three ordered Pauli rotations](ChargeLimit/TurnComplex.lean).
   The inverse product has the factors in reverse order at negative
   arguments. For a single link $v$, [one constant $K$](ChargeLimit/TurnEstimate.lean)
   bounds every entry of $R(zv)-I$ by $u=K\|v\|_\infty |z|$ in a common
   neighborhood. Here $R$ is the continued adjoint representation.
2. [Orthogonality](ChargeLimit/TurnOrthogonal.lean) continues from the
   real axis with a transpose. Its [diagonal identity](ChargeLimit/TurnDiagonal.lean)
   is $-2(R_{aa}-1)=\sum_b(R_{ba}-\delta_{ba})^2$.
   Thus same-color errors are at most $2u^2$. This is the extra power
   needed by the single-insertion trace.
3. [Place the color blocks](ChargeLimit/TurnPlace.lean) on translated
   diagonals including the seam signs. For one direction the squared
   row sums of absolute values total at most $108\sum_x u_x^2$ and
   the same-color absolute entries total at most $24\sum_x u_x^2$.
   The [three relative bounds](ChargeLimit/TurnSparse.lean) therefore
   hold with constant $600s$ for $\sum_x u_x^2\le s^2\le1$, $s\ge0$.
   The [reverse direction](ChargeLimit/TurnHopping.lean) uses the
   inverse site permutation and a transpose. On the real axis this
   agrees with the adjoint in the article.
4. The [Wilson continuation](ChargeLimit/TurnWilson.lean) agrees
   exactly with the physical Hermitian Wilson operator at real arguments.
   [Summing four directions](ChargeLimit/TurnAssemble.lean) gives
   $4800KL|z|$. Taking $r$ small enough places the whole family in the
   [relative determinant neighborhood](RELATIVE.md). Regularity on the
   real slice follows from [continuity on four links](ChargeLimit/TurnRegular.lean).
5. The [inverse chart estimate](ChargeLimit/CoordinateField.lean)
   gives $V=\mathrm{Tree.lift}(A,1)$ and $L^2\le3C^2d(V)^2$ with
   a single $C$ for all periods. Shrinking $\delta$ finishes the claim.

The existence proofs for $K,C,r,\delta$ use local differentiability
and continuity. The displayed constants quantify the subsequent
operator bounds, without assigning a numerical value to the final
physical radius.
