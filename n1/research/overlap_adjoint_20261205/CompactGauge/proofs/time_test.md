# A compact time test for the positive spectrum

## Spatial marginals near zero

Use the [physical core](local_charges.md) and put
$\widehat h(E,k)=\int h(t,y)e^{iEt-i k\cdot y}dt\,d^3y$.
For each continued component $V$, [the point form](operators.md)
defines $D^{-s}\Phi_V\Omega$ with $s$ sufficiently large.
Restore $(1+E)^{2s}$ in its joint spectral measure to obtain
a polynomially bounded positive measure $\mu_V$ with
$$
 \|D^j\phi_V(h)\Omega\|^2=
 \int_{E\ge |k|}(1+E)^{2j}|\widehat h(E,k)|^2\,d\mu_V(E,k).
$$
By [the invariant line](vacuum_fibres.md) the atom at
the origin is the absolute square of the vacuum value.
For $0<d\le1$,
$$
       \mu_V(0<E\le d)\le C d^\kappa,\qquad
       \kappa=3\ \text{for odd fields},\quad
       \kappa=2\ \text{for even fields}.                           \tag{1}
$$
For a nonnegative unit-integral smooth $f$ supported
in $|t|+|y|<1/4$ one has $|\widehat f|\ge1/2$ on
$0\le E\le1, |k|\le1$. Put $A=\phi_V(f)$. For odd
parity the vacuum value of $\{A^*,A(0,y)\}$ is the
spatial Fourier transform of the sum of the momentum
marginals of $A\Omega$ and the spatial reflection
of that of $A^*\Omega$. By locality this function
is zero outside $|y|\le1$, and by the sum of the
two squared norms it is bounded. Fourier inversion
gives a bounded density dominating each positive
summand. Integrate over $|k|\le d$ to get (1).

For even parity use $[A^*,[H,A(0,y)]]$. The inner
commutator differentiates the compact time test,
preserving locality. The surviving vacuum terms are
$$
  \langle A\Omega,H e^{-iy\cdot\mathbf P} A\Omega\rangle+
  \langle A^*\Omega,H e^{iy\cdot\mathbf P} A^*\Omega\rangle .
$$
Thus the spatial marginal with one factor $E$ has
bounded density. On $d/2<E\le d$ this gives a bound
$C d^3/(d/2)$ on the unweighted mass. Sum on the
successive dyadic shells. This argument works on open
frame components too, using the full fibre invariant
line. It needs no regularity of a density in $E$.

## Construction by differentiation

Use the positive-energy multiplier of
[the compact filter](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7f715f686954d99f6fac0ac55de252bb826c5425/n1/su3/proofs/filter.md).
We give a direct compact-support construction without
an infinite product or a support theorem. Fix $\tau>0$
and take
$$
 g(t)=
 \frac{\mathbf1_{\{|t|<\tau\}}\exp(-(1-t^2/\tau^2)^{-3})}
      {\int_{-\tau}^{\tau}\exp(-(1-v^2/\tau^2)^{-3})\,dv}
$$
with numerator defined as zero outside the open
interval. With $h=1-t^2/\tau^2>0$, the complex disc
of radius $\tau h/64$ about $t$ satisfies
$|(1-z^2/\tau^2)/h-1|\le3/64$.
There $\Re(1-z^2/\tau^2)^{-3}\ge h^{-3}/2$,
by the absolute geometric expansion of the inverse
cube. The derivative estimate on the disc gives
$$
 |g^{(n)}(t)|\le C\,n!(64/\tau)^n h^{-n}e^{-1/(2h^3)}
                       \le C^{n+1}(n!)^{4/3}.                    \tag{2}
$$
Indeed the maximum over $h>0$ of the last two
$h$ factors is $(2n/(3e))^{n/3}$ for $n>0$ and
$n!\ge(n/e)^n$ by integration of $\log$. Every
fixed derivative tends to zero at the endpoints,
justifying extension by zero.

For $p\ge2$, $q=p+5$ and $L\ge3$ put
$d=L^{-q}$, $b=2q\log L$, $M=b^2/d$ and set
$$
 \eta_L=
 \frac1{\cosh b}
 \sum_{\substack{n\ge0\\\mathrm{even\ Taylor\ series}}}
        \frac{(b^2-iM\partial_t)^n g}{(2n)!}.                      \tag{3}
$$
For each fixed derivative order $j$, (2) at $n+j$
and the binomial expansion majorize the absolute
series by $C_j\sum_{n\ge0,\ \mathrm{Taylor}}
x^n/(n!)^{2/3}$ with $x=b^2+C_j M$, increasing the
constant at zero if necessary. Use $(2n)!\ge(n!)^2$
and absorb $(n+j)^{4j/3}$ in a geometric factor.
Hölder with exponents $3/2,3$ applied to
$((2x)^{3n/2}/n!)^{2/3}2^{-n}$ bounds that sum
by $(8/7)^{1/3}\exp(2(2x)^{3/2}/3)$.
Consequently the series converges in every smooth
norm inside one fixed support and
$$
 \operatorname{supp}\eta_L\subset[-\tau,\tau],\qquad
 \|\partial_t^j\eta_L\|_1\le C_j\exp(C_j M^{3/2}).
                                                                    \tag{4}
$$
Termwise integration gives one and integration by
parts gives $(-i)(-iE)=-E$, hence
$$
           \widehat\eta_L(E)=\widehat g(E)
                  \frac{\cos\sqrt{ME-b^2}}{\cosh b}.               \tag{5}
$$
The quotient is defined by its entire series.
On $0\le E\le d$ its modulus is at most one.
On $E\ge d$ it is at most $2e^{-b}=2L^{-2q}$.
The first derivative costs respectively $M/2$ and
$M L^{-2q}$, by $\sinh u/u\le\cosh u$ on the first
interval and $|\sin u/u|\le1$ on the second,
including the common endpoint. The bounds in (5)
therefore retain a fixed Schwartz majorant also
after one time moment, with an extra factor $C M$.
The test generally has complex values. Its integral
and support impose no corresponding suppression at
negative energies.

## Vacuum and flux estimates

Use spatial radius $R\ge3$ and $L\ge R$. For a
component with zero vacuum value and any fixed smooth
compact spatial profile $\chi$, (1) and (5) give
$$
 \|D^j\phi_V(\eta_L\otimes\chi_R)\Omega\|
              \le C_j R^3 (L^{-q\kappa/2}+ L^{-2q}).              \tag{6}
$$
Use $|\widehat\chi_R|\le R^3\|\chi\|_1$ below $d$,
and the fixed rapidly decreasing $\widehat g$ against
the polynomial measure above $d$. The atom was removed
before applying (1). A derivative of the field multiplies
by at most $d$ on the lower interval, and only changes
the fixed upper constant on the higher one. A spatial
moment costs $R$ and a derivative of the spatial test
costs $1/R$. The bound remains valid under time
translations and convolutions with compactly supported
complex measures of mass one and uniformly bounded
total variation in a common compact interval. Include
the enlarged support in the radius condition.

Take the chiral rows of (1) of
[the local construction](local_charges.md). For either
row write $X_R$ for the localized operator with time
test (3), $T$ for its enclosing operator. Odd vacuum
values vanish. The enclosing action on the invariant
line is zero by the independent norm identity
[before taking the spatial limit](full_cone.md)
transferred in [the fibre proof](vacuum_fibres.md).
Thus for every fixed homogeneous compact word $A$,
at sufficiently large $R$,
$$
 \begin{aligned}
  (X_R-T)A\Omega&=(-1)^{|A|} A X_R\Omega,\\
  \|D^j(X_R-T)A\Omega\|&\le C_{j,A}R^3 L^{-q}
                                     \le C_{j,A}R^{-p-2}.           \tag{7}
 \end{aligned}
$$
Use (3) of the local construction and the fixed higher
energy bound of $A$. This proves convergence on the
dense local span in all energy powers for both rows,
independently of the spatial plateau, width, $p$,
$L\ge R$ and additional time convolutions just given.
More generally for normalized tests with spacelike
margin tending to infinity, convergence in those
seminorms holds precisely if the vacuum errors go
to zero in those seminorms. Sufficiency follows from
the first line of (7), necessity from the unit.
No such assertion is needed for a fixed real time
test or the complex conjugate of (3).

For each physical current $J$ the exact operator
conservation law gives, before the limit,
$$
 [H,X_R]=-\sum_{\substack{1\le i\le3\\\mathrm{spatial\ axes}}}
             J_i(\eta_L\otimes\partial_i\chi_R),\qquad
 [P_i,X_R]=-i J_4(\eta_L\otimes\partial_i\chi_R).
$$
Indeed $i\partial_t J_4+\partial^i J_i=0$ and
$\partial_t J_4=i[H,J_4]$ in the Euclidean components.
Each separate shell is spacelike to the support of
$A$ at large $R$. Pass it through $A$ by locality,
then (6) on the vacuum costs at most $C_{j,A} R^2 L^{-q}$
in graph order $j$. These bounds are uniform under
any fixed bounded range of time shifts. Integrating
the translated commutator gives zero leakage in the
limit. The local span is invariant under $H,P_i$ by
differentiated smearing. Thus (7) with one extra
power passes the commutators to the same translation
generators and gives time-independent rows.
