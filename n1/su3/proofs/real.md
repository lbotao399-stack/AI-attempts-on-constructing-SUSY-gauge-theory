# A real stress integral from the local supercurrent anticommutator

OpenAI Codex, 2027-01-01. E14.2, F08. We prove a second
generator limit with the dyadic average of
[real smearing §1](../../research/overlap_adjoint_20261205/overlap_joint_stress_real_dec27.md).
The estimate here comes directly from exact local action
and the vanishing invariant-line term, using no mass
decomposition. Use the representation of [momentum](momentum.md).

## 1. A second zero of the spatial density

For either physical $J_4$ in plateau pick the odd
operator $A=J_4(f)$ of filter §1 with
$f(t,y)=f_0(t)f_1(y)$ real of integral one, both
factors of integral one, supported as there.
The Fourier transform of
\[
                K(y)=\langle\Omega,\{A^*,A(0,y)\}\Omega\rangle
\]
gives the positive spatial density in that proof,
up to the Fourier convention. It has bounded
derivatives of every order by compact support.
Moreover $\int K(y)\,d^3y=0$. Indeed insert a real
cutoff equal to one on a sufficiently large ball
and integrate the translated $A$ first. The resulting
operator is $J_4(f_0\otimes(\chi_R*f_1))$. The
convolution is one on the smaller ball obtained by
subtracting the fixed bump radius. Plateau (3)
therefore replaces its anticommutator with $A^*$
exactly by the global one. Its vacuum value vanishes
by the two global adjoint equations of phase §1.
Since the nonnegative smooth density has a minimum
at the origin, Taylor's theorem gives
\[
      \mu_{J_4}(0<E\le d)\le C d^5,\qquad 0<d\le1 .                 \tag{1}
\]
Indeed bound its spatial marginal for the bump
by $C|\mathbf k|^2$ on the ball and divide by
$|\widehat f|^2\ge1/4$ on the indicated cone slice.
No cancellation of two signed spectral measures
was used. Positivity holds for the **sum** with
the adjoint in the reverse order.

This gives also a useful weak cutoff limit for real
supercharges. At any fixed real compact smooth time
test $\eta$ the spatial measure of $J_4$ weighted by
$|\widehat\eta(E)|^2$ is bounded by $C|\mathbf k|^2$
near zero: use the same proof with that time factor
of integral one and a spatial bump whose transform
is bounded below near zero. On spatial shells
$2^{j-1}<R|\mathbf k|\le2^j$ in this neighborhood,
and on the innermost ball $R|\mathbf k|\le1$, the
localized vacuum charge has norm
$\le C_L R^{1/2}2^{-Lj}$ for every $L$, with $j=0$
for the ball. Outside the neighborhood get any
inverse power of $R$ by spatial Fourier decay and
polynomial growth against the time test. A fixed
odd local word $B$ has
$\|\mathbf1_{|\mathbf P|\le u}B\Omega\|\le C_B u^{3/2}$
by the first argument of filter §1 with its own
support. Sum the products to bound the pairing
against $B\Omega$ by $C_B/R$. Moving the fixed word
in filter (5) to the other side now proves weak
convergence between local vectors for fixed real
profiles, also for their actual finite adjoints.
This argument yields no strong convergence with a
fixed real time test.

## 2. Sixth power for all tensor components

In the local supercharge actions on $J_4(f)$ the
vacuum-side second order of the product vanishes.
On the first order each row is bounded by
$2H^{1/2}$ in norm, with the spectral projections
commuting on the graph. Thus for $0<E\le d$ the
squared norm of the projected variation is at most
$4d$ times that of the projected $J_4(f)\Omega$.
The two opposite contacts before adding them in
momentum (1) give, by (1) here and spinor inversion,
\[
       \mu_{T_{4\nu}}(0<E\le d)+
       \mu_{\widetilde T_{4\nu}}(0<E\le d)\le C d^6                 \tag{2}
\]
for each $\nu$. The fixed bump is bounded below
in Fourier modulus in this region. The means of
these two tensors vanish by the same equations.

The bound holds for all components. Indeed under a
fixed boost the energy of the cone slice is at most
a fixed multiple of $d$. Apply covariance of the
vacuum point distributions, or equivalently use
the transformed smears with their lower bound on
a correspondingly smaller cone slice. The transformed
second index ranges over an invertible matrix while
the first is the transformed fourth vector. With
the identity and three nontrivial boosts along
the coordinate directions these four first vectors
span the complexified vector space. This gives (2)
for every first index by finite linear combination,
increasing constants on fixed larger compact slices.
Both tensors transform as tensors by shells §2 and
locality (2) with the same continuation. Their
difference is $C^1$. Its trace is
$-3\partial\cdot R^{\rm ax}$. Hence every derivative
of $R^{\rm ax}$, then $C^3$ and then $\Theta$, obey
the sixth power and have zero vacuum value. This
step keeps the curl at zero mass.

## 3. Real averages

Take real $h_R(t,y)=R^{-1}\eta(t/R)\chi(y/R)$ with
$\eta$ smooth of mass one supported in $(-1/4,1/4)$.
In this section set $h^{[n]}=n^{-1}\sum_{n<j\le2n} h_{2^j}$.
Let $V$ be any component of the tensors just bounded.
For $1\le R\le S$ the absolute cross pairing of its two
smeared vacuum vectors at any fixed graph order $l$
has bound
\[
 C_L R^3 S^3\int (1+E)^{2l}(1+SE)^{-L}\,d\mu_V
                                      \le C'_l(R/S)^3 .             \tag{3}
\]
Use (2) below $1/S$, then dyadic shells up to energy
one, then polynomial growth, taking $L$ sufficiently
large. The ordered geometric sum is $O(n)$, so the
graph norms on the averaged vacuum are $O(n^{-1/2})$.

For each fixed local $B$, both improvements at
components $4\nu$ commute with $B$ for large radius
since only spatial derivatives occur, supported
after smearing in the exterior. The stress commutator
equals that of $-H$ or $-iP_j$ exactly there. To see
this take the commutator of momentum (1) with $B$
and use graded Jacobi. Each localized charge acts
as its global one on $B$ and also on its single
variation by plateau (3), since the time width of
this term is below $R/4$. Thus the left side acts
by the commutator of twice the mixed bracket, and
projection gives the assertion. This uses no strong
limit for those real odd smears. The individual
plateaux remain sufficient at each scale. Moving $B$
through the difference and using energy (5) with
(3), we conclude on $\mathcal D_{\rm loc}$, in every
energy graph order, at rate $O(n^{-1/2})$,
\[
       -\Theta_{44}(h^{[n]})\to H,\quad
       i\Theta_{4j}(h^{[n]})\to P_j,\quad
       C^{1,3}_{4\nu}(h^{[n]})\to0 .
\]

The first four operators are symmetric on smooth
vectors by singlecone (1), stress reflection and
the factor $i$ on the mixed component. For a
self-adjoint realization on the entire space put
$e^{-u_nH}$ on each side with $u_n=2^{-10n}$.
These are bounded symmetric operators by energy
(5). The change on any fixed smooth input in
each fixed graph order is $O(2^{6n}u_n)$ by (5)
at one higher order and
$\|(1-e^{-uH})\psi\|\le u\|H\psi\|$. The same
holds for each fixed real linear combination.
The local span is a core for the resulting limiting
linear combination of the generators by the cone
and heat approximation. Thus the bounded realizations
converge in strong resolvent sense: apply the two
resolvents at $z\notin\mathbb R$ to vectors
$(G-z)\psi$ from this core for the limiting generator
$G$, subtract, and use the uniform bound
$|\Im z|^{-1}$ on the dense range. This is a second
identification on the same full Hilbert space.
