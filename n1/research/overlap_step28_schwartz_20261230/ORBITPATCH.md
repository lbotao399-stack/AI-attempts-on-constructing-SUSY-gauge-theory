# A pure Wilson probability sufficient for the physical endpoint

[Guide](README.md) · [Short-interval estimate](NEARRAY.md) · [Free energy](FREEENERGY.md) · [Verification](VERIFY.md)

Let $V=N^4$, with $N$ the coarse period. In the original fine gauge
field space use the compact, gauge-invariant event
\[
 \mathcal A_\delta=\{U:\exists g,\ \max_e\|(U^g)_e-1\|\le\delta\}.
\]
Here $g$ is any **fine** site gauge transformation. The
[restricted integral](ChargeLimit/OrbitPatch/Admit.lean) $Z_W(\delta)$
is the original pure Wilson weight integrated over $\mathcal A_\delta$.
Neither $Z_W(\delta)$ nor the expense below contains a determinant.

## Finite theorem

[`OrbitPatch.law_exists`](ChargeLimit/OrbitPatch/Law.lean) proves that
for every article cutoff $c$ there are $x_0\ge1$ and $K>0$ such that
for **all** $N\ge1$, $x\ge x_0$ and $\beta\ge x^2$,
\[
 \rho_N(0)\, Z_W(1/x)
 \le \exp\!\left[K\left(V/x^2+1\right)(1+\log\beta)\right] Z_0 .
\]
Here $\rho_N(0)$ is the free massless Pfaffian with the article's
antiperiodic seams, and $Z_0$ uses the physical Berezin orientation
and the original massless tilt. In particular, if
$Z_W\le e^q Z_W(1/x)$, then
\[
 \frac{\log Z_0-\log Z_W-\log\rho_N(0)}{V}
 \ge -\frac{q}{V}-K(1/x^2+1/V)(1+\log\beta).
\]
See [`Law.lower`](ChargeLimit/OrbitPatch/Relative.lean). The
[limit theorem](ChargeLimit/OrbitPatch/Limit.lean) combines this
with the massless upper bound. Along arbitrary filters with
$N,\beta,x\to\infty$, $\beta\ge x^2$ eventually, and both displayed
error terms tending to zero, the physical relative pressure converges
to [the Brillouin integral](FREEENERGY.md) $P(0)$.

The finite comparison is unconditional. The limit theorem in this file
requires a pure probability estimate at a suitable radius. The
probability in question can tend to zero, provided its negative
logarithm is $o(V)$. The gauge group in the event matters. Requiring all
links to be small in the original frame could cost a positive multiple
of $V\log x$.

## Proof and normalization

**Orbit averaging.** On the coarse space use the maximum distance $d$
from the link operator norm. For $L=\beta V$ put
\[
 D_L(Y)=\frac{\exp[-L d(Y,1)]}
 {\int\exp[-L d(Y^g,1)]\,dg}.
\]
The denominator uses site Haar probability. The
[orbit mean is exactly one](ChargeLimit/OrbitPatch/Weight.lean),
and $D_L(Y)\le e^{2Ls}D_L(Y')$ if $d(Y,Y')\le s$,
by [gauge isometry](ChargeLimit/OrbitPatch/Cost.lean) and two triangle
inequalities. Every invariant density integrates to the same total
after insertion of $D_L$.

Use a continuous bump equal to one up to radius $4a$ and zero at and
beyond $8a$. Whenever some representative is within $a$ of the identity
and $e^{\beta a}m(a)\ge2$, with $m$ the one-link Haar ball probability,
[the orbit mean of the bump times $D_L$ is at least $1/2$](ChargeLimit/OrbitPatch/Retain.lean).
Indeed, after moving to that representative, rotations within $a$
of the identity at every site contribute at least
$m(a)^V e^{-3La}$ to the denominator. Beyond $4a$ the numerator is at
most $e^{-4La}$. This proof needs no choice of a gauge representative
as a measurable function of the field.

**From fine to coarse.** Use $a=2/x$.
An admitted fine field has a coarse representative within $a$ by
the two-link formula. Its fine plaquettes are within $4/x$ of one.
The input density includes a continuous invariant guard on the fine
plaquettes, supported in a fixed collar and equal to one throughout
this inner region for large $x$. The exact tree-coordinate
[disintegration](ChargeLimit/OrbitPatch/Integral.lean) and orbit
average therefore put [at least half of $Z_W(1/x)$](ChargeLimit/OrbitPatch/Source.lean)
in the coarse input. On the output side the integral of the physical
density with the orbit factor and an outer chart bump is
[at most $Z_0$](ChargeLimit/OrbitPatch/Weights.lean).

**Change of the Wilson weight.** The common free coordinates in the
two-link fiber are held fixed. Changing coarse links by at most $s$
changes fine links by at most $s$, so every plaquette moves by at most
$4s$, including possible repeated edges. The smooth cutoff is Lipschitz
in the group distance and positive on a fixed collar. On the smaller
guarded collar the ratio of its values is at most $\exp(4K_c s)$
when $4s$ is sufficiently small. The energy changes by at most $4s$.
The [full price](ChargeLimit/OrbitPatch/Plaquettes.lean) for all
$96V$ faces is at most $\exp[384 V(\beta+K_c)s]$. No division by a
cutoff value near the edge of its support occurs.

**Sampling.** The uniform chart gives $r=C/x$ for the input angle
bound. Take $D=\lceil\beta^2\rceil$ in [the short grid](NEARRAY.md).
The coarse displacement is at most $s=C'/D$, and the outer bump equals
one on the sampled configurations. [Combining the estimates](ChargeLimit/OrbitPatch/Comparison.lean)
costs at most
\[
  2(48D)^n n\,\exp\!\left[
      12 V/D+2\beta Vs+384 V(\beta+K_c)s\right],\quad
  n=1+\lceil K' r^2 V\rceil .
\]
All restrictions are [verified uniformly](ChargeLimit/OrbitPatch/Feasible.lean)
for $\beta\ge x^2$ and $x$ large, using the cubic single-link Haar ball
bound. The logarithm of the price is at most
$K(V/x^2+1)(1+\log\beta)$. The proof allows zero modes at individual
configurations and uses no mod-four assumption.
