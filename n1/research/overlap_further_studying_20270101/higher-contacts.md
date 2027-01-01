# Several ordered contacts in one signed sector

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Use the tree, finite conventions and marked assumptions of
[the separated contact](contact-limit.md). Independent review pending.

Fix $j\ge1$ and $m=2j$. Take $m$ real smooth squared profiles
$f_i=u_i^2$ of disjoint support at fixed physical distance. In the
original functional define
\[
 F_a(\mathbf f)=z_N^m\int\rho_{-j}\prod_i M(f_i),\qquad
 T_a^I(\mathbf f)=z_N^m\int\rho_{-j}
       \prod_{i\in I}L(f_i)\prod_{i\notin I} M(f_i).
\]
Then for **any** subset $I$ and fixed physical period $d$,
\[
             |T_a^I(\mathbf f)-F_a(\mathbf f)|
                         \le C_{d,\mathbf f,j}(t_N+a^2).           \tag{1}
\]
The labels in $I$ select ordered contact terms themselves. There is
no assertion about the other terms of an iterated current identity.

## 1. Two bounds before using the kernel

For the centered mass word, the projection to $\nu=-4j$ is automatic.
With that restriction all the degree-lowering deletions vanish. For
nonnegative profiles we have a positive measure on the gauge fields
and the $m$ insertion sites by §4 of
[the finite comparison](index-contact.md). We need the following
bounds on it.

* With disjoint fixed profiles, $F_a(\mathbf f)\le C$. The same holds
  with **one** extra multiplier $b_x/t_N^2$ on one mark, for the
  translated plaquette square of [the pair proof §1](contact-limit.md).
* With all profiles one, $F_a(1,\ldots,1)\le C a^{-p_m}$ for a finite
  exponent $p_m$. This is only a cutoff bound at fixed period.

For the first statement, use $m$ independent commuting square-zero
labels and their product coefficient. For the single extra multiplier
the linear proof is unchanged. Choose the label fractions $1/m$.
The integrated quadratic recursion is pairwise the same as for the
two labels. For degree at least three the original
[Collision (10)–(11)](../overlap_adjoint_20261205/overlap_division_collision_dec24.md)
applies since its inputs are the same bounds for degrees one and two.
Explicitly the higher remainder satisfies
$|R_s|_s\le C L^{-1/5}|R_{s+1}|_{s+1}+C' r^2 L^{-7s/100}$
on the inductive full bound $|G_{s+1}|_{s+1}\le K r L^{-(s+1)/25}$.
All quadratic lifts at the bare level and all scalar subtractions of
degree two and above vanish on the given profiles. The degree-one
scalar vanishes by the charge of the singletons (the numerical
extraction and gauge coefficients preserve charge modulo four).
Equivalently divide out the one-label factors of the subtracted
functional, whose coefficients are bounded by the terminal bound
and the zero one-label expectations. This proves the first statement.

For the second statement run the **unsubtracted** linear and connected
recursion with zero initial terms of degree at least two in the exponent.
Do not use a convergence bound for an unrenormalized product.
Here is a direct majorant. Write $L$ for the block factor. In the norm of
[Connected (1)–(3)](../overlap_adjoint_20261205/overlap_division_connected_dec24.md)
use label radii
\[
              r_{s,i}=\delta L^{-5N} L^{-\ell(N-s)}/m
\]
where $\ell$ is fixed large enough that $C L^{1-\ell}\le1/4$.
At birth the linear cost is $O(\delta L^{-5N})$ or smaller, since
$b_N^*$ in the pair proof is bounded. In each step the change of
radii gains at least $L^{-\ell}$ on the linear term. The nonlinear
cost is at most $P L^{s/100}$ times the square of the input cost
before that gain. Thus all nonscalar costs stay at most
$C_0\delta L^{-5N}$ by induction, choosing $\delta$ small once.
The scalar costs extracted per output root satisfy the same bound
up to a fixed constant. They are kept in the exponent. At level $s$
there are $O_d(L^{4s})$ roots. Summing all scalar costs at the smaller
final radii gives a bounded total. The terminal absolute bound used
in [Scalar §4](../overlap_adjoint_20261205/overlap_division_scalar_dec24.md)
therefore applies with the original vacuum. Undoing the radii gives
$p_m=(5+\ell)m$. This argument involves no division by a sector
partition function and accommodates arbitrary coincident sites.

## 2. The product estimate

Choose disjoint smooth buffer profiles $h_i$ equal to one near
$\operatorname{supp} f_i$. Let $d'_x$ be the maximum fundamental
defect used in §3 of the pair proof. On the minimal kernel set
\[
 \Delta_i=\Pi(A(f_i)-f_i)\Pi,\qquad
 B_i=C\Pi\big(h_i d'+a^2 h_i+e^{-c/a}1\big)\Pi .
\]
Then $-B_i\le\Delta_i\le B_i$. Use the fixed-link mixed determinant.
For several indefinite entries its absolute value is bounded by
the same mixed coefficient with each $\Delta_i$ replaced by $B_i$.
Indeed expand $\Delta_i=(B_i+\Delta_i)/2-(B_i-\Delta_i)/2$, use
positivity term by term, and sum by multilinearity. This step does
not assume positivity of the localized current contact.

Expand the difference in (1) over nonempty subsets of $I$ carrying
$\Delta_i$. Terms with at least one exponential error are at most
$C e^{-c/a}a^{-p_m}$ after integration, by the second bound in §1
and the collar. In the rest all enlarged profiles remain disjoint.
Terms with an $a^2$ factor cost $O(a^2)$ by the first bound. For a
term with at least one $d'$ factor retain just one such factor and
bound the others by the collar. Apply Cauchy–Schwarz to the positive
measure of §1 and use $(d'_x)^2\le\sum b_x$ with the finite list
of offsets. This costs $O(t_N)$. Extra kernels vanish by degree.
There are finitely many terms, proving (1).

Consequently any selected separated limit for one of the two sides
identifies the other with it in the prescribed order of limits. For
example a physical chiral moment law would transfer its $\xi^j$ to
these ordered contacts. Neither the uniform-profile estimate above
nor (1) permits removal of the separation or joint growth of volume
and cutoff. In particular this does not imply a law for the integrated
topological distribution.
