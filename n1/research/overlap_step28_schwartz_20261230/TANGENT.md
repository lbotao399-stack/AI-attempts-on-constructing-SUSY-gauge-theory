# Four Euclidean derivatives test the forward spectrum

[Guide](README.md) · [Word construction](GRAM.md) ·
[Local fluxes](FLUX.md) · [Finite differences](STEPS.md) · [Tube and spectrum](FLOW.md)

## The criterion

Assume [`Gram`](ChargeLimit/WordGram.lean) and the four
[shift laws](ChargeLimit/WordShifts.lean) on finite sums $x$ of Euclidean
words. The last norm inequality of [the scalar criterion](GRAM.md) is
**excluded** from these hypotheses. Put
\[
 F_x(t,a)=G(x,S(t,a)x),\qquad g_x(t)=\operatorname{Re}F_x(t,0).
\]
For every $t>0$ and $x$, ask for a real $p=(p_0,p_1,p_2,p_3)$ with
\[
 g'_x(t)=-p_3,\qquad
 \left.\partial_r F_x(t,r e_i)\right|_{r=0}=-i p_i
 \quad (0\le i<3).
\]
Require also, for every complex two-spinor $u$,
\[
 \operatorname{Re}\sum_{\alpha,\beta,\mu}
 \overline{u_\alpha}u_\beta \sigma^\mu_{\alpha\beta}
 \eta_{\mu\mu}p_\mu \ \ge 0,
 \qquad \eta=\operatorname{diag}(-1,-1,-1,1). \tag{P}
\]
This is [`PauliTest`](ChargeLimit/AxisData.lean). The vector $p$ is
unique for each $(t,x)$ and need not have unit mass. It describes
first variations of an unnormalized matrix element. The directions
and matrices agree with `Paper.Target`.

[`ShiftLaw.pauli_iff` and `ShiftLaw.evolution_iff`](ChargeLimit/PauliTest.lean)
prove equivalence with the [norm test](STEPS.md) and with existence of
a compatible nondegenerate tube evolution, respectively. Thus (P) gives
the forward spectrum **before** spatial rotations or boosts are constructed.
There is no assumption of momentum operators, joint spatial
differentiability, convergence of charge operators or uniqueness of the vacuum.

## Sufficiency

**The three axes suffice.** The [Pauli calculation](ChargeLimit/ConeIff.lean)
gives $|\mathbf p|\le p_3$. To obtain all directional derivatives, fix
$t,x$, abbreviate $F(a)=F_x(t,a)$ and set $v(a)=jS(t/2,a)x$ in the Gram
completion. Reflection gives
\[
 F(a+b)-F(a)-F(b)+F(0)
 =\langle v(-a)-v(0),v(b)-v(0)\rangle .
\]
Hence the [norm of the residual](ChargeLimit/SpatialResidual.lean) is
at most $2g_x(t)-\operatorname{Re}(F(a)+F(b))$. For $ra,rb$ with purely
imaginary first derivatives the bound is $o(|r|)$, by the
[two-sided slope argument](ChargeLimit/ResidualSlope.lean). Induction on
the coordinates gives the derivative $-i\mathbf p\cdot a$ in every
direction $a$. In particular its norm is bounded by $|a|H_x(t)$, where
$H_x=-g'_x\ge0$.

**Propagation along a segment.** Write $B_r(x,y)=G(x,S(t,ra)y)$.
The representative shifts can be nonlinear. The [reflected shift law](ChargeLimit/ShiftPairing.lean)
still makes $B_r$ sesquilinear, and
$B_r(y,x)=\overline{B_{-r}(x,y)}$. Polarization first gives existence
of $d=\partial_r B_r(x,y)|_0$. For $|c|=1$, subtract the diagonal
derivatives on $x+ic y$ and $x-ic y$. The imaginary part of the difference
is $4\operatorname{Re}(c d)$. The parallelogram law for $H$ follows
by differentiating the corresponding identity for $g$. Thus
[`Tangent.mixed_bound`](ChargeLimit/MixedTangent.lean) gives
\[
 |d|\le |a|(H_x(t)+H_y(t))/2 .
\]
Apply this at time $t/2$ to $S(t/4,0)x$ and $S(t/4,ra)x$.
The result bounds the derivative of $F_x(t,ra)$ at **every** real $r$
by $|a|H_x(t)$. The [mean value inequality](ChargeLimit/WordGradient.lean)
bounds $|F_x(t,a)-F_x(t,0)|$ by the same expression.

**From derivatives to finite differences.** At the time endpoint prescribe
$g_x(0)=\operatorname{Re}G(x,x)$, without evaluating $S(0,0)$. Reflection
and the squared norm of a difference imply
$2g_x((s+t)/2)\le g_x(s)+g_x(t)$, including $s=0$.
For $r_n=t/2^{n+1}$ this gives
\[
 t\{g_x(t-r_n)-g_x(t)\}\le r_n\{g_x(0)-g_x(t)\}
\]
by induction. Divide by $r_n$ and [take the limit](ChargeLimit/EnergySecant.lean)
to get $tH_x(t)\le g_x(0)-g_x(t)$. In particular
\[
 |F_x(t,a)-F_x(t,0)|\le g_x(0)-g_x(t)
 \quad (|a|\le t). \tag{Q}
\]
Only Euclidean reflection and differentiation enter this estimate.

**No loss from diagonal testing.**
[`ShiftLaw.diagonal_iff`](ChargeLimit/WordDiagonal.lean) makes (Q)
equivalent to the vector test. One extends by density and tests every
phase of the complex number on the left. In the joint commutative
operator algebra, each real-part inequality is equivalent to the
corresponding character inequalities by
[`Comparisons.quadratic_iff`](ChargeLimit/CharacterReal.lean).
The character value of $1-J(t,0)$ is real nonnegative, so the diagonal
and vector tests give exactly the same scalar inequalities.

## Necessity

The norm test supplies an interior holomorphic tube action. Its
[first variation](ChargeLimit/WordVariation.lean) along Euclidean lines
is real-linear in the direction. Reflection forces the spatial derivative
at zero displacement to be purely imaginary. Apply (Q) to $S(t/2,0)x$,
at time increment $rs$ and displacement $ra$, where $r,s>0$ and $s\ge|a|$.
Then
\[
 |F_x(t+rs,ra)-F_x(t+rs,0)|\le g_x(t)-g_x(t+rs).
\]
Divide by $r$ and take the [right limit](ChargeLimit/WordSlope.lean).
The common time derivative cancels. Taking $s=1,a=0$ gives $H_x(t)\ge0$,
and $s=|a|$ for $a\ne0$ gives the sharp directional bound. The three axis
derivatives determine $\mathbf p$, and the same residual argument identifies
every directional derivative. Taking $a=\mathbf p$ recovers the closed cone,
including its vertex. The reverse Pauli calculation finishes (P).

The remaining physical problem is to obtain these scalar identities and
positivity on a generating family for the selected signed lattice limits.
The equivalence by itself proves no such estimates for that sequence.
