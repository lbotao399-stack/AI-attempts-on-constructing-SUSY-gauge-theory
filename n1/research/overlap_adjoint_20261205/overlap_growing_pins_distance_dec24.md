# Exponential decay in the minimum total pairing distance

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.2, C15 and C18. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the mass integral (1)–(5)](overlap_growing_pins_integral_dec24.md)
and [paths (1)–(5)](overlap_growing_pins_paths_dec24.md)
through **c20bfa4dd0e2dd1450cd8b8afed1be2c214c946a**.

For an even list $J$ of $n$ distinct fine and retained slots
let $D(J)$ be the least total fine graph distance among all
perfect pairings of the slots, with $D(\varnothing)=0$.
All estimates below hold for arbitrary $n$, with fixed
constants independent of $n$. For every $0\le m\le1$ we obtain
$$
 \boxed{\begin{aligned}
 \frac{\int|[\theta_J]\mathcal P_M|\,d\mu_\beta}{Z_M}
    &\le C^{n} e^{-c D(J)/b^2},\\
 \frac{\int|[\theta_J]\mathcal P_M-p_M\operatorname{Pf}K_J|
                                         \,d\mu_\beta}{Z_M}
    &\le C^{n} e^{-c D(J)/b^2-c\beta^{3/4}/b^4}.
 \end{aligned}}                                                      \tag{1}
$$
Odd coefficients vanish. $K$ includes $P_B$ in its inverse,
whereas the two scalar weights in the second line use **no**
such additional term. This distinction matters on singular fields.

## 1. Direct Pfaffian with distance weights

The estimate on each product of a matching alone could lose
a factorial. Instead partition into aligned cubes of side $b^2$
in fine sites. This divides $N$ for all sufficiently large $j$ by
[lift (1)](overlap_growing_pins_lift_dec24.md). Each external row
is supported in its own cube, since $b$ divides $b^2$. Write
$r(X,Y)$ for periodic cube graph distance. For a complex number
$z$, multiply **every** matrix entry of the $X,Y$ block of $K$
by $z^{r(X,Y)}$, including $z^0=1$. Call the skew matrix $K(z)$.
For an absolute $\delta>0$,
$$
          \sup_{|z|\le e^\delta}|\operatorname{Pf}K(z)_J|
                                     \le C_{10}^{n}.                \tag{2}
$$

To prove this, write $d(X,Y)$ for minimum fine distance.
Fix $X,Y$. Put $f$ equal to distance to $Y$ truncated above
by $d(X,Y)$, hence constant on each of $X$ and $Y$.
Let $G_f=e^{\alpha f}G e^{-\alpha f}$ with
$\alpha=2^{-22}/b^2$. The conjugation error on $L'$ is
less than $1/(56b^2)$ by lift (6), so its conjugate has
Hermitian part at least $\operatorname{Re}L'/2\ge T/90$.
Consequently
$$
 \|T^{1/2}G_f T^{1/2}\|\le90,\qquad
 (F G F^T)_{XY}=e^{-\alpha d(X,Y)} F_X G_f F_Y^T ,
$$
with $F_X$ the rows assigned to $X$. Use one copy of the
full fine Hilbert space per cube. The matrix of rows is block
diagonal with blocks $F_X T^{-1/2}$. Each row norm is uniformly
bounded by paths §1. Between this matrix and its transpose
put the operator whose block $X,Y$ is
$$
       z^{r(X,Y)} e^{-\alpha d(X,Y)}
                        T^{1/2}G_f T^{1/2}.
$$
The function $f$ may depend on both cubes. The middle operator
need only be bounded. The resulting external matrix is skew.
Since
$$
 b^2(r(X,Y)-4)\le d(X,Y),\qquad
 d(u,v)\le b^2(r(X,Y)+4)\quad(u\in X,\ v\in Y),
$$
each block norm is bounded by $C e^{-(2^{-22}-\delta)r(X,Y)}$.
Take $0<\delta<2^{-22}$. Periodic shell counting bounds both
sums of block norms, uniformly in the number of cubes.
The contact in $K$ is unchanged, and can be included by
appending an identity to the row matrix and $B_0$ to the
middle operator in direct sum. The exterior determinant
bound of lift (5) proves (2).

Each monomial in the Pfaffian has degree at least the
least total cube distance of a perfect pairing, which is
at least $D(J)/b^2-2n$. Divide by the actual least pairing
power and use the maximum principle on $|z|\le e^\delta$.
At $z=1$ this gives
$$
             |\operatorname{Pf}K_J|
       \le (C_{10}e^{2\delta})^n e^{-\delta D(J)/b^2}.              \tag{3}
$$
Both the radius and the constant per slot are independent of $b$.

## 2. Paths with rough pairs

Take a nonempty family in paths (3) with $l$ paths visiting
$q\ge l$ distinct charge pairs. Include $P_M$ in the baseline
$P$ of integral (5). The visited pairs have site set of size
at most $q$. The indicator that all occur in $B$ is necessary.
Therefore the integrated weight of their remaining Pfaffian
in units of $Z_M$ is at most
$$
                  A^q e^{-c_6\beta^{3/4}q/b^4}.                    \tag{4}
$$
Use (3) on the remaining external slots and paths (4) for
the $q+l$ matching edges of the paths. Half their exponents,
together with the exponent in (3), give
$e^{-cD(J)/b^2}$ by the triangle inequality. The charge
steps cost zero distance. The remaining half permits
summing every free choice by the row bound $C_8 b^{13}$.

For precision, fix the subset of starting ends in $J$, at
most $2^n$ choices. In their order fix the positive numbers
of pairs visited on each path, at most $2^q$ compositions.
At each visit sum the entering auxiliary slot over the full
fine slot set, with its mate determined. For the last edge
sum the end over $J$, which has no duplicate slots.
After (4) we may drop the distinctness restrictions for
this nonnegative summation. The direct part already has
the uniform bound (3) irrespective of which ends remain.
There are no path labels to permute. The total after factoring
out $C_{11}^n e^{-c D(J)/b^2}$ is thus at most
$$
        \sum_{\substack{q\ge1\\\text{visited pair counts}}}
        \left[2A\max(1,C_8 b^{13})^2
                     e^{-c_6\beta^{3/4}/b^4}\right]^q
           \le e^{-c_{12}\beta^{3/4}/b^4}.                         \tag{5}
$$
This follows uniformly from lift (1).
Equations (3) and (5) prove (1) with the absolute value
**before** gauge integration. The proof includes the
contribution on $p_M=0$, where the direct term vanishes.

## 3. What is bounded after gauge integration

At $P=0$, $M=\varnothing$, push the coefficient measures
$c_b^{6V_b}[\theta_J]\mathcal P_\varnothing\,d\mu_\beta$
to straight coarse links and divide by
$c_b^{6V_b}Z_\varnothing$. The first line of (1) bounds
their total variations, also against any fine gauge spectator
of modulus at most one. This follows by the triangle inequality
under pushforward. In the second line the approximating
measure uses the actual retained scalar marginal and the
conditional mean of $\operatorname{Pf}K_J$ under that law.
No absolute continuity of all the true coefficients relative
to this marginal is required. For any nonnegative slot radii
$r_u$ the sum over all $J$ with weights
$\prod_{u\in J\ \mathrm{slots}}r_u$ is bounded, on dropping
the spatial factor, by
$\exp(C\sum_{u\ \mathrm{slots}}r_u)$, with the additional
factor $e^{-c\beta^{3/4}/b^4}$ for the errors. This costs
the actual sum of the radii.

For two slots the first line gives exponential decay between
their sites. For four slots it permits two close pairs far
apart. It does not assert connected decay across that split
or a bound uniform as the sum of the radii diverges. The
widths in lift (1) are unbounded in lattice sites, but
$ab\to0$. Integration of all retained fermions changes
the normalization to the original vacuum. A bound on that
change does not follow by summing (1) over every retained site.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
