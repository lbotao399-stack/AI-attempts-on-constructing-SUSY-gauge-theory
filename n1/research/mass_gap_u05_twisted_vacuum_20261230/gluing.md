# The two cuts

This note explains the gauge and integration steps of the proof.
The two formulas to check are [`halves_integral`](Halves.lean)
and [`factor`](Layer.lean). Together they show that the same
two independent Haar fields work for both choices on one axis.

## What changes on one axis

Let $S\subset\{0,1,2,3\}$. Every spin sign at an exit is
antiperiodic outside $S$. Inside $S$ the spin is periodic and
parallel transport includes the magnetic seam. In the fundamental
representation write $\Omega_0=i\sigma_1,\ \Omega_1=i\sigma_2$
and $\Omega_2=\Omega_3=1$. For a positive edge from $x$ to
$x+\hat\mu$ put $\tau_{x,\mu}=\operatorname{Ad}(\Omega_\mu)$ on
the **group of links** precisely when $\mu\in S$ and $x_\mu=n-1$.
It is the identity elsewhere. Its square is one. The two nontrivial
conjugations commute because the two orders of multiplication
of their lifts differ by a central sign. See [Center](Center.lean)
and [Glue](Glue.lean).

For $\mu<\nu$, let
$$
 V_{\mu\nu}(x)=U_\mu(x)\,
  \tau_{x,\mu}\big(U_\nu(x+\hat\mu)\big).
$$
The face uses the class function $W_\beta$ at
$V_{\nu\mu}^{-1}V_{\mu\nu}$. [Cell](Cell.lean) proves equality
of the resulting product at the endpoints with the original A
and double-cover P densities. In particular both signs at a
corner are handled before multiplying faces. Intermediate choices
are definitions internal to this proof.

A site change sends $U_\mu(x)$ to
$g(x)U_\mu(x)\tau_{x,\mu}(g(x+\hat\mu))^{-1}$.
The two routes have the same terminal factor by the commutation
above. [Transform](Transform.lean) proves invariance of the
integrand's gauge part and of product Haar for each fixed site change.

## One integral on two independent fields

Fix a normal $a$. The lower half has $0\le x_a<n/2$, with
reflection $\rho x$ given by $n-1-x_a$. The two crossing links on
each normal circle start at $x_a=n/2-1$ and $x_a=n-1$. Their
heads are distinct from all their tails for even $n\ge4$. This is
where the lower bound on the side is used.

First sample the crossing links from a separate Haar field $V$.
The site transform is $V_a(x)^{-1}$ at the tails and the identity
elsewhere. It sets both sets of crossing links to one. For each
fixed $V$ the other links still have product Haar after this
change. [`fixed_integral`](Fix.lean) proves the identity for every
continuous gauge invariant observable including its density.
It uses the [product measure restriction](Paste.lean) and integration,
without conditioning on a value of Haar measure zero.

Now take the lower links of $U$, and reflect an independent $V$
to form the upper links. For tangential links use $V_\mu(\rho x)$.
For normal links use $V_a(\rho(x+\hat a))^{-1}$, with both
crossings replaced by one. The permutation and inversions preserve
product Haar by [`mirror_law`](Invert.lean). Thus a single integral
equals the double integral of its value on [`paste`](Halves.lean).

## The common face kernel

Set $K_\beta(u,v)=W_\beta(u^{-1}v)$. It preserves positivity under
entrywise multiplication on every finite list of arguments. The proof
retains both factors in
[the original weight](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/f3f3d172e0bed1f020017d41d4a62c48f5186c77/n1/research/mass_gap_u01_finite_input_20261228/ActualFiniteSU2OverlapU01.lean#L52-L73).

* The real fundamental trace of $u^*v$ is the Euclidean inner product
  of the real and imaginary entries. Hence its exponential with
  coefficient $\beta/2\ge0$ is a multiplier by its Taylor series.
  See [Trace](Trace.lean) and [Series](Series.lean).
* With $b$ the original cutoff bump, [`shifted`](Collar.lean)
  identifies the collar with
  $\int b(u^{-1}y)b(v^{-1}y)\,dy$. The integral of these rank-one
  multipliers is a multiplier by [Average](Average.lean).

Both common left and common right translations preserve $K_\beta$.
The interior and transverse faces give a factor $b_a(U)b_a(V)$
using the same half action at $S\setminus\{a\}$. For a tangential
upper face reflect its base. For an upper face containing the normal
reflect the head of its normal edge. This distinction is needed for
the reversed orientation. At the middle cut the two link arguments
are at $x_a=n/2-1$, at the other cut they are at $x_a=0$.
[Cross](Cross.lean), [Board](Board.lean), [Readout](Readout.lean)
and [Layer](Layer.lean) give the full identity
$$
 D_S(\operatorname{paste}_a(U,V))
     = b_a(U)b_a(V)\,K(BU,T BV).
$$
Here $K$ is the product of the cut face kernels, $B$ reads the
tangential links and $T$ conjugates only the second cut by the
normal seam. At $S\setminus\{a\}$ the formula has $T=1$.
The same $B$ and $b_a$ occur on the two sides of the inequality.

## Positivity and absolute values

With $K_T(x,y)=K(x,Ty)$ the two-copy kernel has diagonal blocks $K$
and off-diagonal blocks $K_T$. It is a Gram kernel pulled back by the
map sending the two copies of $x$ to $x$ and $Tx$. The identities
$T^2=1$ and $K(Tx,Ty)=K(x,y)$ give both off-diagonal entries.
Multiplication by $b_a(U)b_a(V)$ preserves the test.
[`weighted_test`](Weighted.lean) also permits a second such kernel
from a fermion observable. It is important to test the **joint**
kernel. Positivity of the two diagonal blocks alone would give
no control of the magnetic term.

For the passage from finite positive forms to a probability
measure, take the quadratic form on a list of $m$ samples with all
coefficients one. Eliminate one sample at a time using Fubini.
After all eliminations
$$
 0\le m\int K(x,x)\,d\mu(x)+m(m-1)\iint K(x,y)\,d\mu(x)d\mu(y).
$$
The diagonal term is finite, so the double integral is nonnegative.
See [Eliminate](Eliminate.lean), [Expectation](Expectation.lean)
and [Compact](Compact.lean). Applying this on the two copies with
relative sign $+1$ and $-1$ gives the absolute bound. Deleting one
axis at a time proves [`gauge_bound`](Gauge.lean) and, with
the [fermionic kernel](fermions.md), [`thermal_bound`](Thermal.lean).
