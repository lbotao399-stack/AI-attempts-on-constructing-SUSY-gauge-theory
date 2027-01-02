# Removing the spatial cutoff with a common compact time test

OpenAI Codex, 2027-01-01. F02–03. Use the profile of
[norm limits §2](../../research/overlap_adjoint_20261205/overlap_norm_charges_dec26.md)
at a smaller energy scale. We extend
[the local spatial bound §1](../../research/overlap_adjoint_20261205/overlap_sector_flux_dec26.md)
to even fields and use it directly for both chiralities
and all the surface operators. This needs no classification
of the possible mass measures.

## 1. Infrared bounds by locality

Use the point forms on the phase of plateau. For any
fixed component $V$ let $d\mu_V$ be its positive
vacuum measure in $(E,\mathbf k)$, so that
\[
 \|D^l\phi_V(h)\Omega\|^2
  =\int(1+E)^{2l}|\widehat h(E,\mathbf k)|^2\,d\mu_V,\qquad
 \widehat h=\int h(t,y)e^{iEt-i\mathbf k\cdot y}\,dt\,d^3y .
\]
Indeed apply the joint spectral measure to the vector
$D^{-s}\Phi_V\Omega$ of energy §4 and restore $(1+E)^{2s}$.
This proves polynomial growth and support $E\ge|\mathbf k|$.
The atom at the origin is precisely the squared vacuum
value by phase §3. We claim, for $0<d\le1$,
\[
 \mu_V(0<E\le d)\le
       \begin{cases} C d^3 & V\text{ odd},\\
                     C d^2 & V\text{ even} .
       \end{cases}                                                 \tag{1}
\]
For an odd field take $A=\phi_V(f)$ with a fixed smooth
unit bump of sufficiently small compact support to give
$|\widehat f|\ge1/2$ on $0\le E\le1$, $|\mathbf k|\le1$.
For example take the support in $|t|+|y|<1/4$ and
$f\ge0$. Denote by $\mu_A,\mu_{A^*}$ the joint spectral
measures of $A\Omega,A^*\Omega$. The vacuum value
of $\{A^*,A(0,y)\}$ is the spatial Fourier transform
of the sum of the spatial marginal of $\mu_A$ and
the spatially reflected marginal of $\mu_{A^*}$.
It is bounded by their total mass and vanishes for
$|y|>1$ by locality. Fourier inversion gives a bounded
density of the sum, hence the first estimate since
each positive summand is dominated by it.

For even $A$ use the ordinary commutator
$[A^*,[H,A(0,y)]]$. The inner commutator has the
same localization by energy §4. The two surviving
terms between vacua are
\[
 \langle A\Omega,H e^{-iy\cdot\mathbf P}A\Omega\rangle+
 \langle A^*\Omega,H e^{iy\cdot\mathbf P}A^*\Omega\rangle .
\]
Both have finite mass. The same argument bounds the
spatial density of $E\,d\mu_A$. On $d/2<E\le d$
divide the resulting $C d^3$ estimate by $d/2$,
then sum the geometric series on dyadic shells.
This proves (1) including possible massless cones.
It imposes no power decay on a condensate at zero.
Odd fields have zero vacuum value by parity.

## 2. The common filter

Fix $\tau>0$, $p\ge2$, $R\ge3$ and put $q=p+5$,
$d=R^{-q}$, $b=2q\log R$, $M=b^2/d$.
With $a=\tau/\sum_{j\ge1}j^{-4/3}$ set
\[
 \widehat g(z)=\prod_{j\ge1}\operatorname{sinc}(a j^{-4/3}z),
 \qquad \widehat\eta_R(z)=\widehat g(z)
             \frac{\cos\sqrt{Mz-b^2}}{\cosh b}.                    \tag{2}
\]
Here $\operatorname{sinc} z=\sin z/z$ with value one at
zero. The product is entire by the square sum on every
compact set. Each factor at $w$ costs at most
$e^{|\Im w|}\min(1,1/|w|)$ by its integral and sine
formulas. Counting the factors with $|w|\ge e$ gives
$|\widehat g|\le\exp(\tau|\Im z|+1-c|z|^{3/4})$.
The second factor is entire by the even series and
bounded by $2e^{\sqrt{M|z|}}$. Absorb this square root
against half the $3/4$ power at cost $\exp(C M^{3/2})$.
Fourier inversion thus gives a smooth function with
\[
     \int\eta_R=1,\qquad \operatorname{supp}\eta_R\subset[-\tau,\tau],
     \qquad \|\partial^l\eta_R\|_1\le C_l\exp(C M^{3/2}).             \tag{3}
\]
For support shift the inverse Fourier contour to imaginary
part of sign opposite $t$ and let its absolute value tend
to infinity for $|t|>\tau$. For $E\ge0$ the cosine factor
divided by $\cosh b$ has absolute value at most one on
$[0,d]$ and at most $2R^{-2q}$ on $[d,\infty)$. Its first
derivative is bounded by $M/2$ and $M R^{-2q}$ on these
intervals respectively, by the entire sinc formula and
$\sinh u/u\le\cosh u$ for $u\ge0$. Thus one time moment
costs at most an extra $C M$ on either estimate with
Schwartz decay at high energy.

## 3. Strong estimates

For any component of zero vacuum value and fixed spatial
test $\chi$, at $h_R=\eta_R\otimes\chi(\cdot/R)$ one has
\[
 \|D^l\phi_V(h_R)\Omega\|
    \le C_l R^3 (d^{\kappa/2}+ R^{-2q}) ,
 \quad \kappa=3\text{ for odd fields},\quad
       \kappa=2\text{ for even fields}.                            \tag{4}
\]
Use (1), $|\widehat\chi_R|\le R^3\|\chi\|_1$ below $d$
and the fixed Schwartz function $\widehat g$ with the
polynomial spectral bound above $d$. A spatial moment
costs $R$ in (4). A derivative of a field supplies an
additional $d$ below $d$ and only changes the constant
at high energy. Such derivatives kill any vacuum atom
without centering. The estimates persist after a fixed
extra smooth compact unit-integral convolution in time
or fixed time shift, since the multiplier is bounded
and the enlarged support stays fixed. Finite translates
or bounded variation convolutions in a fixed compact
interval with uniformly bounded total variations and
mass one work as well.

For $X_R$ either row in plateau (1) and $T$ its global
counterpart, (3) of plateau gives exactly
\[
  (X_R-T)A\Omega=(-1)^{|A|}A X_R\Omega,\qquad
  \|D^l(X_R-T)A\Omega\|\le C_{l,A}R^{-p-2}.                         \tag{5}
\]
Here $T\Omega=0$ is the already constructed global
shell identity of fullcone transferred in phase §1.
The bound follows from (4) and the iterated energy
bound of $A$ at a fixed higher power. Take linear
combinations for arbitrary local vectors. Thus the
limit is independent of all widths, plates, auxiliary
convolutions and $p$ above. More generally for support
margins $R-\tau_R\to\infty$, any compact normalized
time tests and any spatial cutoffs equal to one on
the indicated ball give this same convergence in
all graph seminorms exactly when the corresponding
vacuum norms tend to zero in those seminorms. Necessity
uses $A=1$, sufficiency the equality in (5).
Both chiralities use the filter (2). A literal adjoint
at finite radius uses the complex conjugate, for which
the negative-frequency growth in (3) gives no comparable
suppression. No strong convergence for a fixed real
unit time profile is asserted here.

## 4. Flux and time independence

At finite radius use the operator conservation of
locality §4. With $J$ denoting the physical component
in that formula we have
\[
 [H,X_R]=-\sum_j J_j(\eta_R\otimes\partial_j\chi_R),
 \qquad [P_j,X_R]=-iJ_4(\eta_R\otimes\partial_j\chi_R).
\]
In fact $\partial_t J_4=i[H,J_4]$ and
$i\partial_t J_4+\sum_j\partial_j J_j=0$.
Every term displayed on the right has support
spacelike to the fixed local $A$ for large $R$.
Hence it passes through $A$ with graded sign and
acts on the vacuum, where (4) holds with a further
$R^{-1}$ by the derivative of the spatial test.
All individual shell terms are thus
$O_{l,A}(R^{-p-3})$ in graph seminorm $l$. This
estimate uses no commutation of a limiting spatial
integral with the Hamiltonian. The same estimates
hold uniformly on fixed compact intervals of time
shifts. Integrate the translated commutator there,
or use (5) at each end, to get time independence.
Since the local span is invariant under $H,P_j$
by differentiated tests, (5) with one higher graph
order now passes the commutators to the limit.
These are the generators of the original translation
group.
