# The fourth cumulant and the second spatial moment need no subtraction

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Same tree, physical hypotheses and selected limits as
[Chiral contacts](chiral-contacts.md). Independent review pending.

In the pure mass direction there is a stronger conclusion than removal
of two arbitrary local polynomials. In the logarithm of the actual
regulated integral the only undetermined term is a multiple of
$\int f^2$. The proof uses the running normalization of the individual
mass marks, even inside a collision.

Use $A_k,B_f,L_k$ as in Chiral contacts (3), and write
$G(f,g)$ for the symmetric polarization of $2A_1$. Use fixed smooth
compact tests, on periods large enough to contain them. Write
$F(f)=\int f$, $D(f)=\int f^2$, with no complex conjugation. Take any
real $h\ne0$ with $F(h)=0$, and at the same cutoff and period set
\[
                c=\frac{A_1(h)}{D(h)} .
\]
Then, at each fixed order,
\[
 \boxed{\quad
  e^{-ct^2 D(f)}B_f(t)
     \ \longrightarrow\ \cosh\big(t\sqrt{\xi}\,F(f)\big).
 \quad}                                                               \tag{1}
\]
In particular the **raw** two-sector difference obeys
\[
             A_2(f)-\tfrac12 A_1(f)^2
                        \longrightarrow -\tfrac1{12}\xi^2 F(f)^4 .      \tag{2}
\]
For a real linear function $u$ on the chart,
\[
 G(u^2 f,f)-G(uf,uf)
     \longrightarrow \xi\big(F(u^2 f)F(f)-F(uf)^2\big).                \tag{3}
\]
The left hand side integrates $(u(x)-u(y))^2 f(x)f(y)/2$
on one positive ordered pair measure. Neither a gradient subtraction
in (3) nor a local fourth cumulant in (2) survives. In particular
for $f\ge0$ and a nonconstant $u$, (3) gives the physical square
in the units of the mass field when divided by the indicated
positive variance factor. The result does not prove a strictly
positive limit or bound $c$.

We use convergence in the ordered sense. The limsup in the period
of the limsup in the cutoff of the absolute error is zero along the
selection. This formulation needs no further common subsequence for
the separate unbounded scalar coefficients.

## 1. A short test that allows coincident points

We first work in the fixed-ratio integration. Write $a_s=a_0 L^{-s}$,
$x_s=x+s\ell$ and use $p_s=C(1+b_s+S_s)^C=x_s^{o(1)}$ as in
[Short distance (1)](../overlap_adjoint_20261205/overlap_short_distance_dec25.md).
Constants and powers in $p_s$ may increase a finite number of times.
Fix a large $q$. Use tests $f_q$ supported in a ball of radius $C a_q$,
with bounded smooth norms in units $a_q$, uniformly in the center.
For one fixed bounded linear slope $u$ we claim
\[
 \begin{split}
  \limsup_N |L_2(f_q)| &\le C_\epsilon a_q^4 x_q^{-3+\epsilon},\\
  \limsup_N |G(u^2 f_q,f_q)-G(uf_q,uf_q)|
                 &\le C_\epsilon a_q^4 x_q^{-1+\epsilon}.
 \end{split}                                                          \tag{4}
\]
The constants are independent of the period $d\ge3$ and $q$. Here
$0<\epsilon<1$. We give the estimates because an arbitrarily small
loss in a *power of the spacing* would not suffice.

### Linear and multiple marks

Use the pure fine column of Chiral contacts §3, with its actual
moving orientation. There are no higher bare entries in the
nonscalar exponent. In particular do not add the old optional pair
calibration for two labels. At $s\ge q$ a single mark has rooted cost
at most
\[
                          p_s\,a_s/x_s .                             \tag{5}
\]
In fact [Witness (2), (3), (14)–(15)](../overlap_adjoint_20261205/overlap_running_witness_dec25.md)
give a bounded moving vector at level zero and at level $s$ a
coefficient bounded by
$C a_0^4 L^{-4s}L^{3s}\beta_0/\beta_s\le C a_s/x_s$.
Both chiralities are included in the matrix bound. The columns
cost a bounded factor in the test norm before evaluating $f_q$.

Use resolution $\rho_s'=C_0 b_s a_s$ throughout $s\ge q$ in
[Tests §1](../overlap_adjoint_20261205/overlap_division_tests_dec24.md).
To check this choice, $b_{s+1}/b_s\le L^{1/10}$ after a delay,
$b_s a_s\le\rho_s'$, and $a_s/\rho_s'\le C L^{-9/10}$.
The difference of a test from its value at the child root costs
$C(1+n)L^{-9/10}$ on an input support of cover $n$, both in
supremum and in the rescaled Lipschitz seminorm. These are the
inequalities used for the constant reading and the column induction
of Short distance Lemma 1(a). Neither the bilinear matrices nor the
columns depend on this norm. Evaluating $f_q$ costs at most
$C(1+b_s)$ per label. The same bounds hold for a profile restricted
to the descendants of an output support, with its norm there,
since the connected representation retains the original arguments.
In particular the rooted bound before evaluation can be used on
different test tuples at different output supports.

Let $A_s(I)$ now denote the nonscalar array on a label set $I$,
and $W_s(I)$ the scalar extracted in that step. These arrays do
not include accumulated scalars. For $2\le j=|I|\le4$, $s\ge q$,
\[
                  |A_s(I)|+|W_s(I)|\le p_s (a_s/x_s)^j              \tag{6}
\]
per root, with fixed spare cover units. Indeed start with zero
multiple entries at the finest level. By
[Connected (2)–(3)](../overlap_adjoint_20261205/overlap_division_connected_dec24.md)
the forcing from proper subsets is at most $p_s(a_{s+1}/x_{s+1})^j$
by induction in $j$. The same-size linear transfer costs $CL$,
including all children. Iterating from $s+i$ thus gives a series
bounded by a constant times
\[
         (a_s/x_s)^j\sum_{i\ge0}(C L^{1-j})^i p_{s+i}.
\]
Here $C$ is fixed before $L$, as in the linear estimate of Short
distance Lemma 1(c), and $CL^{-1}<1$. Equation (1) there bounds
the series by an increased $p_s$. Extra output cover units are
taken in the final step using the ordinary input exponent. Scalar
terms are estimated by the same recurrence with no propagation
of already extracted constants. This proves (6) without a
separation condition.
### Scalars at the fine levels

At cover $n$ there are at most
$C(1+n)^4(1+b_s)^4(a_q/a_s)^4$ roots contributing, by the
diameter bound of Tests. Thus the absolute scalar sum for $j=4$
at level $s$ is bounded by $p_s a_q^4/x_s^4$.

For $j=2$ symmetrize the two positions. The test difference in (3)
is $\frac12(u_1-u_2)^2 f_q\otimes f_q$. At each support subtract
the same constant $u_*$ from both $u_i$ and expand the square into
three product tests. Choose $u_*$ at one point meeting the ball.
On the test sites the additional cost is at most
$C(1+n)^2(1+b_s)^C a_s^2$, by the diameter bound and the resolution
$\rho'_s$. For clarity one can extend $u$ from the ball by a
smooth cutoff with bounded slope after subtracting the value at
its center. A periodic smooth extension with that Lipschitz bound
also handles nonsmall supports. The powers of $1+n$ are paid by
spare cover. In summing over roots the two powers of $a_s$ cancel
the remaining $a_s^{-2}$. The absolute sum for this combination
is at most $p_s a_q^4/x_s^2$. Summing the two bounds over $s\ge q$
gives the two right hand sides of (4). In particular no estimate
on the absolute scalar sum of an unweighted pair has been used.

### Coarser levels and the terminal expectation

Normalize each input temporarily by dividing by $a_q/x_q$. In the
second test first subtract $u$ at the ball center and put the two
powers of $a_q$ outside, so the remaining profiles have bounded
scaled norms. By (5)–(6) the nonscalar costs at $s\ge q$ are then
at most $p_s L^{-j(s-q)}$ per root. Their sums over roots at $q$
are at most $p_q$. Below $q$ use the distinguished mark estimate
of Short distance Lemma 1(c). The linear part on the sum over roots
costs $C_A L^{-3}$ and products of at least two factors cost $p_q$
times the product of sums. This gives
\[
              |A_s(I)|_1+|W_s(I)|_1
                          \le p_q L^{-29(q-s)/10},\qquad s<q .
\]
The subscript denotes the sum over roots. The coarse scalars are
therefore summable at cost $p_q$.

Here is the volume step in more detail. For each nonempty sublist
remove the **whole** one-cell scalar exponent $\sum_{I,s}W_s(I)$
from the bare generating function, before taking any coefficient.
The remaining coefficients have limsup at most $p_q$ independently
of $d$. Use the reflected copies of the cell in
[Short distance §3](../overlap_adjoint_20261205/overlap_short_distance_dec25.md)
with faces at the allowed link planes. Use a common sufficiently
small label radius $r=1/p_q$ with a large power. For one-cell sets
the weighted rooted sum at $s\ge q$ is at most $r p_s L^{-(s-q)}$
by (5)–(6), and below $q$ at most $r p_q$. The sum over cells at
a root costs one spare cover unit. With the power in $r$ increased,
these sums are small even after multiplication by the nonlinear
constant of Connected. Sets meeting $m\ge2$ cells pay
$\exp(-2c_0(m-1)L^{19s/20})$ at large $s$, by
[Composite products (13)–(15)](../overlap_adjoint_20261205/overlap_composite_products_dec25.md).
The same recurrence as (11) of Short distance, here with constant
radii and no $\Lambda_s$ factor, bounds the multiple-cell terms
by $r\exp(-c_0 L^{19s/20})$ after increasing the fixed onset and
the power in $1/r$. There are only a fixed number of steps below
that onset. The scalars internal to one cell cancel exactly. The
sum of the other scalars at radius $r$ is $O(d^4)$ by the same
cover estimate. The terminal density count of
[Volume (4)–(5)](../overlap_adjoint_20261205/overlap_antiperiodic_volume_dec25.md)
bounds the filled coefficient by $(C r^{-j})^{M_c^4}$ with $M_c$
cells per axis.

To justify taking the chessboard root, first fix $d,q$. With only
finitely many cells the terminal estimate on these scalar-removed
words already gives a bound depending on $d,q$, without reflection
positivity. Compare to the common-schedule completed words at the
same cutoff. Their nonscalar starting exponents coincide in this
direction by Chiral contacts §3. Their scalar difference for one
cell is bounded at fixed $d,q$ by taking the difference of the two
logarithms of the normalized one-cell expectations. Both series
have bounded coefficients and constant one. Take a subsequence
realizing the limsup and then limits of these finitely many scalar
differences. Reflection of the removed scalars follows from the
covariant placements of Composite products §6, including exchange
of the two chiralities. The common completion has no scalar or
field changes between different cells with this buffer. Thus the
limiting cell words are finite linear combinations of completed
words and have their reflected positive matrices by
[Translations §§3–4](../overlap_adjoint_20261205/overlap_schedule_translations_dec26.md)
and its reflection hypotheses. Volume (6) now gives the stated
bound $C r^{-j}$ in each cell. No positivity at finite cutoff
was assumed.

Taking the logarithm of the scalar-removed expectation costs at
most another $p_q$, since the degree is fixed. Restoring the
normalizations, the coarse and terminal terms together cost at
most $p_q a_q^4/x_q^4$ in the first test and $p_q a_q^4/x_q^2$
in the second. This proves (4).
## 2. Removing the two marginal coefficients

Return to the common schedule on the **same** microscopic integral.
For each fixed smooth compact test the local ambiguity of Chiral
contacts (2) gives
\[
 \begin{split}
 A_1(f)&=\tfrac12\xi F(f)^2
                +aD(f)+ b\int\sum_\mu(\partial_\mu f)^2+o(1),\\
 L_2(f)&=-\tfrac1{12}\xi^2 F(f)^4+e\int f^4+o(1).                   \tag{7}
 \end{split}
\]
Here $a,b,e$ are numbers depending on the cutoff and period,
independent of $f$. They include the finite changes from the
number-free prescription.

To verify the form of (7) before knowing any boundedness of the
coefficients, use the microscopic translation average on the scalar
logarithm of [Translations (5)](../overlap_adjoint_20261205/overlap_schedule_translations_dec26.md).
It gives constant coefficients times fine-lattice quadratures of
products of derivatives of total order at most two for the pair and
zero for the quartet. All sites of evaluation are fine sites by
[Products (8)](../overlap_adjoint_20261205/overlap_schedule_products_dec26.md).
The coefficients have at most polynomial growth in the inverse
fine spacing. Indeed (6) there bounds the scalar per root with the
profile test norm. Testing the Taylor monomials separately costs
at most a fixed polynomial in the cover and the scale parameters
on short supports. On the other supports the Taylor subtraction
is zero. The number of roots per physical volume is $a_s^{-4}$,
the scale parameters are bounded by powers of the inverse fine
spacing, and the number of levels grows at most logarithmically.
The moving vectors are bounded. Thus Poisson summation on each
smooth fixed test permits replacing every quadrature by its
integral with $o(1)$ error. Integration by parts and averaging the
identity over the proper signed permutations give (7). One can
do this last averaging even if the auxiliary prescription is not
invariant, since the bare expressions and the separated limits
are invariant. No separate limit for $a$ is used.

Choose a nonzero real smooth bump $f_q$ by scaling one fixed test
as in (4). Then $\int f_q^4$ and $D(f_q)$ are fixed positive
multiples of $a_q^4$. At each fixed $q$ apply (7) and (4) to the
fourth cumulant. The limsup of $|e|$ is at most
$C_\epsilon x_q^{-3+\epsilon}+C a_q^{12}$. For the gradient take
$u$ of unit slope. In the polarization of the quadratic form
$\int\sum_\mu(\partial_\mu f)^2$ the difference in (3) is
\[
       \int \nabla(u^2 f)\cdot\nabla f
                -\int \nabla(uf)\cdot\nabla(uf)=-D(f).
\]
The corresponding difference for $D$ is zero. The nonlocal term
of (3) on $f_q$ is $O(a_q^{10})$. Thus the limsup of $|2b|$ is
at most $C_\epsilon x_q^{-1+\epsilon}+C a_q^6$. Let $q$ increase
**after** the two limsups. Both $e$ and $b$ tend to zero. This
proves (2) and (3). Using $h$ in (7) gives $c-a=o(1)$. Subtract
$cD(f)$ at degree two of the logarithm and apply Chiral contacts
(4) from degree six on. Exponentiating the resulting convergent
coefficients proves (1).

In particular two disjoint translates with relative phase $i$
and total weight one suffice in (1), since only $D(f)$ has to
vanish in the limit. The [three-translate formula](three-profiles.md)
has exact cancellation of both terms at *finite* cutoff without
the extra running estimates.

## 3. What can still concentrate

One can replace the signed calibration $A_1(h)$ by a nonnegative
calibration with no change in (1). Take any fixed nonnegative
smooth bump $g$ and a disjoint translate $g'$ on the chart. Use
$h=g-g'$. Even if $A_1(g)$ becomes large, the difference
\[
            A_1(h)=2A_1(g)-G(g,g')
\]
is bounded below by $-G(g,g')$, a bounded quantity in the ordered
limits. In fact $\liminf c\ge0$ in these limits. Use (7) with
successively smaller nonnegative bumps. Positivity of $A_1(f_q)$
implies $\liminf c\ge-C a_q^4$ for each $q$. Hence the positive
part $\max(0,c)$ is an equivalent calibration.

If a subsequence has finite $c\to c_*$, the bare pair measure on
compact windows converges weakly to
$\xi\,dx\,dy+2c_*\,dx\,\delta_x(dy)$, by polarization, positivity
and approximation on compact sets. The fourth cumulant needs
no additional local term. Even without bounded $c$, (3) and
polarization give convergence of the pair measure multiplied by
$|x-y|^2$ on compact windows, with no diagonal mass. To extend
from tensor tests use a nonnegative cutoff equal to one on a
given compact set in both variables for the local mass bound,
then uniform approximation there.

These estimates concern the physical chiral scalar in the Ward
problem. They do not evaluate the full charge matrix, identify
the unweighted local pair term, or interchange the fixed-profile
and growing-period limits.
