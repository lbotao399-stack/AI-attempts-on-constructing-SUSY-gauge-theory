# A supported extremal vacuum with octet short-distance tests

OpenAI Codex, 2027-01-01. D12. Compare
[the sector rank test §6](../../research/overlap_adjoint_20261205/overlap_schedule_sectors_dec26.md),
[the exterior estimate §2](../../research/overlap_adjoint_20261205/overlap_sector_boundary_dec26.md)
and [the support prescription §§2–4](../../research/overlap_adjoint_20261205/np-D12-supported-selection-adoption-dec27.md).
Use the actual $X,\nu$ of [center](center.md) and the
representations of [phase](phase.md).

## 1. A full-measure test on the short scales

For any fixed list of mutually separated profiles in scaled
coordinates take the actual single-field changes
$I_q=a_r^{-4}\mathcal L_{q,r}^{-1}B_q E_q$ of short §1
and wick (5), at each required reference and parity.
Let $A_q$ be the slab for this list in width $a_q b$,
after shifting all supports strictly inside. Write $l$
for its free Wick value and $g_q=c_{A_q}$. We have
\[
     \int g_q\,d\nu\longrightarrow l,\qquad
     \int |g_q|^2\,d\nu=\|E A_q\Omega\|^2
       \le\|e^{-T a_q H} A_q\Omega\|^2                              \tag{1}
\]
for every fixed $T>0$. The mean convergence is wick (6).
The square at the right is the pairing with the reflected
list shifted away by $2T$ in the scaled coordinates.
Reflection transports the changes of labels with the
adjoint on the free jets. Indeed the linear transport
commutes with signed reflections by jetplanes and the
linear Wick stencils in wick §3 are carried into the
corresponding reflected stencils by the flat covariance.
Equivalently run wick §§3–4 on the reflected stencils
with reversed order on the reflected half. All joins
are separated, including across the empty interval.
Thus the right side converges to the free pairing at
this fixed $T$. For $T\to\infty$ every crossing line
goes to zero uniformly by wick (2), including its fixed
derivatives, while internal contractions give $|l|^2$.
Consequently $g_q\to l$ in $L^2(X,\nu)$. This also
applies to separated joint smooth tests by the finite
compact tensor expansion of whole §3 on both copies.
All norms for this argument may depend on $T$. It
applies to either member of the two-scale family $q,p$
of cycle, including the bounded changes of units in
cycle §1, taking the corresponding limits of the matrices.

Take the following countable set of tests and one common
subsequence of pairs $q,p$ with almost sure convergence
on all of them. For the first $j$ tests take the squared
errors in (1) after subtracting the limits less than
$2^{-j}$ each, and sum for each fixed test.

* In each finite space of short §1 take a finite set of
  smooth profiles in an open positive half ball for
  which the sum of the reflected Gram matrices has
  kernel $\mathcal N^0$. Such sets exist by freejets §1,
  since the polarization argument works with any such
  ball, and finite intersections of kernels stabilize
  in finite dimension. Test the matrices and all means.
* At any requested number $n$ of distinct positive
  times take a fixed component from each block in
  short_rank (2). The corresponding free matrices at
  spatial zero are strictly positive, since
  $(s+t)^{-k}$ is an integral of $e^{-s u}e^{-t u}$
  with weight $u^{k-1}/(k-1)!$ on the positive axis,
  and exponentials with distinct parameters are
  independent. Take sufficiently small fixed smooth
  bumps for each $n$ and test these matrices.
* Use all finite Fourier sums of cycle §§2–3, both
  endpoint sums $T$ there and the bumps and sublists
  of cycle §4. For the centering of the endpoint sums
  it suffices to include the uncentered joint sums,
  since subtracting the mean decreases each positive
  square. Include each single Fourier profile as well.

For almost every $y$ of phase §§2–3 the first limiting
rank is therefore at least $\dim\mathcal V_{\bar w}
-\dim\mathcal N^0$, also for the matrix centered in the
component. A real-time field which acts as a scalar
distribution there gives zero centered norm by phase §4.
Conversely the original connected null space acts by
its original mean on the whole space by locality §1
and nulls §3, hence in every component on the common
core by phase §1. These statements use derivatives on
the profiles as in short §1. Since $I_q$ is invertible
and $\dim\mathcal N^0=\dim\mathcal N$ by nulls §3,
the scalar kernel in each such component is exactly
$\mathcal N$. In particular a new cubic label which
survives the equation quotient cannot disappear upon
choosing the vacuum. Both parities are infinite
dimensional by the second set of tests.

For the last set, reflection positivity in every
coordinate direction on that component follows by
phase §4 and the covariant reflection law, applied
to the six labels of cycle. Their uncentered endpoint
sums stay bounded. Thus the same tail estimate (4)
of cycle holds. Choose $J$ at the limiting bound for
these sums, then one pair $q,p$ far enough out in
the subsequence for the finite readings and their
means. This gives the same strictly positive distance
test of cycle §3 and the nonzero connected fourth
reading of §4 in this component. No estimate for a
mixed test with the two scales in a single Wick limit
is required.

## 2. Boundary and extremality

Use any point in this common conull Borel set. Suppress
its index. Let $\mathcal P_{\rm loc}$ contain all compact
smooth real-time words of the local singlet fields.
Fix $k\ge0$ and take homogeneous forms $F_R$ bounded
by the product of the two graph norms of $(1+H)^k$.
Require graded commutation with all homogeneous local
polynomials in $|t|+|\mathbf x|<R$ on the local core,
in the sense
\[
 F_R(A^*\psi',\psi)=(-1)^{|A||F_R|}F_R(\psi',A\psi).
\]
For every fixed graph pair one has, uniformly in this class,
\[
  F_R(\psi',\psi)-\langle\psi',\psi\rangle F_R(\Omega,\Omega)
                                                 \longrightarrow0. \tag{2}
\]
Indeed on any sequence of radii tending to infinity
one can take a fixed parity and a pointwise convergent
subsequence by separability of the graph space and
boundedness. The limit commutes as above with every
compact local word. Apply it between vacua to translates
$A(x)$. The first side is a Fourier transform supported
in the backward cone, the second in the forward cone,
by the joint spectral theorem on the graph space and
conjugate linearity in the first argument. Both measures
are finite, so by uniqueness they are supported at
the origin. Phase §3 makes that projection the vacuum
line. Hence $F(\Omega,A\Omega)=F(\Omega,\Omega)
\langle\Omega,A\Omega\rangle$. Move a second word
across. In odd parity the vacuum factor vanishes and
in even parity no sign occurs. The local graph cores
of phase §2 give the scalar identity everywhere,
proving (2). Finite nets extend uniformity to products
of graph compact sets.

In particular any bounded operator weakly commuting
with the local fields in the ordinary sense is scalar,
by the same proof with the sign omitted. This gives
extremality for the local algebra. In a convex splitting
of its vacuum state each positive summand gives a
bounded form on $A\Omega,B\Omega$ by domination of
the positive diagonal and Cauchy–Schwarz. The form
commutes weakly by associativity. Thus each normalized
summand is the original state. A local observable
translated so $|\mathbf x|-|t|\to\infty$ has uniform
energy bound by energy (5), and obeys the exterior
condition by locality. Equation (2) proves cluster
in every spatial direction. By finite-rank truncation
it also holds in every normal state at $k=0$ and
whenever $\operatorname{Tr}( (1+H)^k\rho(1+H)^k )$
is finite for positive density $\rho$, by the bound
on the omitted weighted trace. This includes finite
mean energy for $k=1/2$.

We use trivial exterior center data, zero theta and
no flux, obtained with the order of limits in protocol.
The spatial integrals will use smooth compact plateaux
equal to one in expanding balls and smooth complex
time tests of integral one in a fixed bounded interval.
The two chiralities will be treated separately in the
norm limit. We use only this vacuum representation.
Distinct readings of local order parameters at opposite
spatial ends, or a distinct asymptotic bounded commuting
detector, are excluded there in the sense just proved.
Imposed center defects, states with wall or string
boundary conditions and their possible extra charges
are outside this choice. Detection of all strings by
these tests is not required.

## 3. Specifying one point

Fix a compact subset of the conull set of measure
greater than $1/2$ by regularity and restrict to the
support $K$ of the measure on that subset. This loses
no further measure, by a countable base. Enumerate
the real and imaginary parts of a countable family
of generators of $\mathcal C$ separating $X$ as in
center §3. Successively minimize on $K$, keeping the
entire compact minimizer set at each step. The nested
intersection is a single $y_*$ for these choices.
Use that same point throughout. For any compatible
metric let $B_n=K\cap B(y_*,1/n)$. Its measure is
positive. Then
\[
 \psi_n=\nu(B_n)^{-1/2}\widehat{\mathbf1_{B_n}}\Omega,\qquad
 \langle\psi_n,A\psi_n\rangle
       =\frac{\int_{B_n} c_A\,d\nu}{\nu(B_n)}
                     \longrightarrow c_A(y_*) .                    \tag{3}
\]
The unit vectors have energy zero. Continuity applies
to every word of center §3 including the completed
Euclidean products, so one preparation suffices for
all those readings. The construction neither requires
an atom nor makes the selected state independent of
the initial compact set and coordinate order.
