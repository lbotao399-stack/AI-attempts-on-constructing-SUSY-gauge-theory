# Spatial analyticity on a derivative subspace

[Guide](README.md) · [Ward in a plane](FLAT.md) · [Fluxes](FLUX.md) · [The spectrum test](STEPS.md)

## The problem with a restricted set of words

To vary a single spatial gap of a word, it suffices to control the
shorter of the two legs at the cut. For the middle cut of an even
word one initially has control only when the points of a leg lie in
a common spatial hyperplane. One may take normal derivatives of the
insertions there. Translating the leg by a finite distance can take
it outside the subspace under consideration.

The application is the argument of
[the 26 December note, sections 3–4](../overlap_adjoint_20261205/overlap_forward_cone_dec26.md).
Here we prove the required analyticity directly on finite words.
We use no joint spectral measure, cone, invariant dense domain of
closed operators, spatial rotations or prior analytic continuation.

## Precise result

Use the positive semidefinite Gram form $G$ and weak shifts $S$ of
[the heat construction](STEPS.md). Write
\[
 B_t(y,x)=G(y,S(t,0)x),\qquad E_x(t)=\operatorname{Re} B_t(x,x).
\]
The new input [`Motion`](ChargeLimit/JetMotion.lean) specifies two
commuting linear maps $H,P$ on the complex word space and a spatial
unit vector $a$. Require the scalar derivative formulas, at $t>0$,
\[
 \partial_t B_t(y,x)=-B_t(y,Hx),\qquad
 \partial_r G(y,S(t,ra)x)=i\,G(y,S(t,ra)Px).
\]
The sign of $P$ here is for the **lowered** spatial component.
Only scalar differentiability is assumed. Differentiating the
reflection identities proves symmetry of $H$ and $P$ for $B_t$.

Let $L$ be any complex submodule preserved by $H,P$. Require on
$L$ at every $t>0$ the [one-axis inequality](ChargeLimit/JetPositive.lean)
\[
 |\operatorname{Re} B_t(x,Px)|\le \operatorname{Re} B_t(x,Hx).
\]
`Motion.from_flux` obtains this from the four derivative readings
and the mixed current equations with positive normalization.
This application still needs the two Ward cancellations of those
equations on the chosen subspace.

For $x\in L$ and **arbitrary** $y$,
[`Motion.estimate`](ChargeLimit/JetOrbit.lean) proves on the whole line
\[
 \big|\partial_r^n G(y,S(t,ra)x)\big|
 \le \|y\|_G\|x\|_G(2n/t)^n,\qquad n\ge0.
\]
The seminorm is the one before quotient and completion.
[`Motion.right` and `Motion.left`](ChargeLimit/JetLine.lean) give
real analyticity at every point if either leg belongs to $L$.
This is one-variable analyticity. The other gaps can be fixed.

## Proof on finite words

1. Put $T=H+c$ with $c>0$ and
   $m_A(x)=\operatorname{Re}B_t(x,Ax)$. Since $E_x(t)\ge0$,
   $m_{T\pm P}$ is nonnegative on $L$. Add the two inequalities
   tested on $(T\mp P)x$. The [polarization](ChargeLimit/JetPolarization.lean)
   uses $PTx=TPx$ and symmetry, giving
   $m_T(Px)\le m_T(Tx)$.
2. For $d(t)=E_{Tx}(t)-E_{Px}(t)$, this reads $d'\le c d$.
   [Multiplication by $\exp(-ct)$](ChargeLimit/JetDissipation.lean)
   makes the difference nonincreasing. The Gram contraction gives
   $d(t)\ge-\|Px\|_G^2$. Hence $d(t)\ge0$ for every positive time.
   Take $c$ to zero in the quadratic polynomial in $c$. This
   [proves](ChargeLimit/JetShift.lean) $E_{Px}\le E_{Hx}$,
   including any contribution from zero energy.
3. Now $E_x'\le0$ and $E_x''=E_{Hx}\ge E_{Px}$. Also $E_{Px}$
   is nonincreasing. The [two mean value estimates](ChargeLimit/JetDifference.lean)
   on $[t,t+s]$ and $[t+s,t+2s]$ yield $s^2 E_{Px}(t+2s)\le E_x(t)$.
   [Iteration](ChargeLimit/JetStep.lean) gives
   $s^{2n}E_{P^n x}(t+2ns)\le E_x(t)$. For $n>0$ use $s=t/(2n)$.
   The squared norm of $S(t,ra)P^n x$ is $E_{P^n x}(2t)$
   by reflection and the weak semigroup law. Cauchy–Schwarz and
   repeated scalar differentiation give the stated estimate.
4. The inequality $n^n/n!\le e^n$ gives a geometric bound on
   the divided derivatives. The real and imaginary parts each
   have a Taylor expansion for $|h|<t/(2e)$ by the
   [two-sided remainder](ChargeLimit/JetTaylor.lean) and
   [convergence proof](ChargeLimit/JetSeries.lean).
   [`Jets.analytic` and `Jets.identity`](ChargeLimit/JetAnalytic.lean)
   combine the parts and give uniqueness from all derivatives at
   one point. Reflection gives the other leg.

The derivative and flux identities are obligations on actual word
entries. No sign condition on individual Pfaffian weights is
introduced. Nothing here proves the existence or regularity of the
required signed limits.
