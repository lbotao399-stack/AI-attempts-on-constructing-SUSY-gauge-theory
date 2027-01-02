# Removing exactly the equation directions

## Transport of a single equation

Take the [two original variations and the summation row](deletions.md)
in the enlarged simple space through $\bar w$ of [the rank test](rank.md).
Use first the reference, with the actual [matched kinetic data](fit.md).
For a singleton the profile is read at the original descendant
or a fixed number of microscopic steps away. The paths of a kernel
do not move it. Its distance to its level-$s$ root is at most
$C a_s$ by geometric summation. Thus one can measure the single
profile in units $a_s$. Set
$$
 B_s|_\gamma=b_s^{-2|\gamma|},\quad
 D_s=\mathcal D_s B_s,\quad
 L^*_{s,i}=B_s^{-1}\mathcal L_{s,i}B_i .
$$
The star in this display denotes change of units. Write
$\mathcal P_s$ for the readings in these units. A divided
monomial at the parent becomes
$(\ell+\delta)^\alpha/(L^{|\alpha|}\alpha!)$ at a child,
where $\ell$ is displacement in child units and
$|\delta|\le C L$. The proof of [the columns](columns.md)
therefore gives the same estimates with profile ratio $1/L$
and no $b_s$ in the one-step constant. Measuring a bounded
functional against the old, larger units only decreases its
norm. With $\mathcal T_s$ the sum over children,
$$
 \mathcal T_sD_{s+1}=D_s(L^*_{s+1,s})^{-1},\qquad
 \|L^*_{s+1,s}\|\le C_j L^{\bar w-4}.
$$
The smaller-profile argument applies to the same triangular
systems because a change of monomial units preserves their
zero spaces.

For each row $R$ of [the microscopic equations](deletions.md)
start at $N$, then descend to reference $r$,
$$
\begin{aligned}
 c&=(\mathcal P_N D_N)^{-1}\mathcal P_N R,& Q_N&=R-D_N c,\\
 z_s&=(\mathcal P_s D_s)^{-1}\mathcal P_s\mathcal T_s Q_{s+1},&
 Q_s&=\mathcal T_s Q_{s+1}-D_s z_s .
\end{aligned}
$$
The zero readings through $\bar w$ give one additional order
beyond the $L^4$ child count. Thus
$$
 |Q_s|+|z_s|\le C_{J_N}\prod_{i=s+1}^{N}
                   C_{J_i}L_i^{-(\bar w-3)}
$$
omitting $z_N$. Define the effective vector and the missing
lower shifts by
$$
 \mathsf w=c+\sum_{\substack{r\le i<N\\\mathrm{levels}}}L^*_{N,i}z_i,
 \qquad
 r_s'=\sum_{\substack{r\le i<s\\\mathrm{levels}}}L^*_{s,i}z_i .
$$
The transported nonscalar difference of $R-D_N\mathsf w$
is precisely $Q_s-D_s r_s'$ by composition. For all finite
lists through order $j$ require $L(j)\ge(4C_j)^{1000j}$ and
increasing unbounded ratios. These are pre-ratio bounds.
The shift of $c$ costs at most
$$
 C_{J_N}\sum_{\substack{r\le i<N\\\mathrm{levels}}}
       \prod_{l=i+1}^N C_{J_l}^2/L_l
             \le L(J_N)^{-9/10}.
$$

For every $0<\eta<1/10$ this gives
$$
 |Q_s-D_s r_s'|\le C_\eta H_N^\eta M_{s,N}^{-(\bar w-3)}.
$$
Indeed use $\epsilon<\eta/5$ on the product of inherited
constants in each interval and sum $M_{i,s}^{-1+2\epsilon}$
for the shifts. All endpoint factors fit the remaining
allowance by the delays. The finitely many lower steps
only enlarge the constant.

Let $\nu=\dim\mathcal N^0$ and use a homogeneous basis of
the free rows. Their effective columns $\mathsf w_i$ still
have least singular value bounded below by [the leading
jet calculation](deletions.md). At side $D_0$ take
$$
 \mathcal N_{D_0,N}
 =\mathcal L_{N,r}^{-1} B_N\operatorname{span}
                  \{\mathsf w_1,\ldots,\mathsf w_\nu\}.
$$
For $V$ there write
$B_N^{-1}\mathcal L_{N,r} V=\sum_i\alpha_i\mathsf w_i$
in that basis. Then $|\alpha|\le C_\eta H_N^{\bar w-4+\eta}|V|$.
Use the corresponding linear combinations with coefficients
$a_r^4\alpha_i$ of the rows and of their nonscalar differences,
called $R^V$ and $G^V$. Hence for $0<2\eta\le\epsilon\le1/10$,
$$
 |G_s^V|\le C_\epsilon |V| H_s^{\bar w-4+\epsilon}\omega_s,
 \qquad \omega_s=M_{s,N}^{-1/20}.                                  \tag{1}
$$
The actual extra exponent before relaxation is $-1+2\eta$.
This also bounds an individual difference with any coefficient
of the displayed size. It makes no assertion after division
by the possibly small length of a redundant vector.

## Sectors and separated spectators

Apply (1) on the other sectors with the **same** bare coefficients
and the **same** subtractions. One needs the extra $\omega_s$
on the winding difference too. At $N$ use the raw bound in the
preceding display, with $\omega_N=1$. At an intermediate
step compare a common short representative of the reference
*difference* with the true formula. Its altered long part
and every crossed mask carry
$$
 C (x_s H_s)^C\omega_{s+1} e^{-c(n_s/b_s)^{2/3}}
$$
at a distinguished incident occurrence, by
[the winding proof](sectors.md). For a change of unmarked
background the marked array still has this same extra factor.
Propagating on the same cover costs $(1+x_{s+1})^C$ times
$\omega_{s+1}/\omega_s=L_{s+1}^{1/20}$ after division by
the extra weight. This is allowed in the winding sum.
Thus the winding difference retains (1), with the same
additional exponential and a polynomial in $x_s H_s$.
The constant at the reference extraction need not vanish.
Use its difference on the other sector once at its own level.
This reasoning would fail if one bounded the two terms
of $G^V$ separately on every lift.

Let $Y$ be an arbitrary fixed word of polynomial labels with
their own collisions and additional centered observations on
fixed retained levels with bounded Borel coefficients.
Use distance $\delta>0$ from the equation profile $f$ to all
the supports, including the transported observation margins
and periodic images. Integrate out the unused draws first.
The inequality $8L_{s+1}b_s-b_s\ge8b_{s+1}+2$ propagates the
[required margins](halves.md). Conditional draws on overlaps
are left joint. All microscopic arguments are then at least
$\delta/2$ away at sufficiently small spacing. A normalized
retained row from level $s$ has absolute sum at most
$$
 \sqrt{4d}\,n_N^2 M_{s,N}^{-1/2}
       \exp\left(\tfrac12\sum_{\substack{s\le l<N\\\mathrm{waves}}}
                                    |z_l^{\rm wave}|\right)
$$
by the norm of the averaged transport and Schwarz. Here
$z_l^{\rm wave}$ denotes the actual wave adjustment.
This cost is polynomial in $1/a_N$. The same holds for
all fixed stencils and even the uncompensated scalar sums
by [the collision calculation](collisions.md). For a central
mixed label use its finite Wick expansion, the polynomial
moments after scaling and [the compact tail](toral.md).
A derivative in the varied simple links cannot act on those
central operators.

In (2) of [the equations](deletions.md) the link variation
of $Y$ is zero. Every other term contains a kernel joining
the equation to a deleted slot of $Y$ at exponential cost.
The remaining fixed microscopic slots cost a polynomial
by [absolute variation](variation.md) at level zero with
all lengths zero, no events and packing constant the number
of slots. Use the original empty divisor bound. Hence
$$
 |\omega(R^V(f)Y)|\le C_{D_0,Y,f}|V|\,a_N^{-C}e^{-c\delta/a_N}.
                                                                    \tag{2}
$$
This is also a bound in reference units for each simple
return. It does not differentiate a Borel argument. The
equation with $Y=1$ is exactly zero.

## Coinciding polynomial spectators

Let $\mathsf s^0$ be the sum of all scalar emissions of one
occurrence in the reference and set
$G^{\rm ren}=G^V-\mathsf s^0(G^V)$. Besides $Y$ allow any
finite word $O$ of labels near $f$, mutually coincident or
separated, away from $Y$. Denote by $T_N(O)$ its full
ordered insertion with the [translated scalar](translations.md).
For each nonempty subset $J$ of these labels take the terms
of the starting exponent containing the distinguished
$G^V$ and exactly $J$ in [the collision recursion](collisions.md),
including their negative numerical subtractions. Call them
$c_N^G(J)$. Then for bounded $V$,
$$
 \left|\omega\left(\left[
 G^{\rm ren}(f)T_N(O)
 +\sum_{\substack{\varnothing\ne J\subseteq O\\\mathrm{sublists}}}
    \pm c_N^G(J)T_N(O_{J^c})\right]Y\right)\right|
       \le C_{D_0,Y,f,O} a_N^{1/20}.                               \tag{3}
$$
The sign restores the original source order after moving
$J$ just behind the distinguished label. Each correction
is a number or a starting field with all arguments on a
single diagonal, with field weight plus total test orders
at most
$$
       \bar w+\sum_{\substack{i\in J\\\mathrm{labels}}}(\Delta_i-4).
$$

To prove (3), each incident partition has exactly one
part carrying (1). The factor $L_{s+1}^{1/20}$ in forcing
is absorbed with the local costs as in the two-start proof.
The homogeneous coefficient after division by the weights
is at most $C_j L_{s+1}^{-1+1/20+\epsilon}\le1/4$.
For the upward solution $\omega_i\le\omega_s$ at $i\le s$.
Thus the additional factor holds on every distinguished
sublist, also for [the open central symbols](mixed_jets.md)
and the sector differences proved above. A linear central
shift pairs with its incident legs by that same open test.
It has no extra starting counterterm. The scalar remainder
after Taylor subtraction is at most
$C\sum_{\substack{0\le s\le N\\\mathrm{steps}}} H_s^{-9/10}\omega_s\le C'H_N^{-1/20}$,
where the sum is over the contributing steps $s\le N$.
Across separated groups use the extra cover for the traversed
distance. At fixed retained $s$ the density estimate of
[the joint limit](source_limit.md) consequently has an
extra factor $\omega_s$. The smooth central covariance error
and the exceptional compact error are also below the rate
in (3) at fixed side. Integrate the finite remaining steps.
First use the original scalar placement and then expand
the correction exponent on each subset of ordinary labels.
For a given $J$ it regroups exactly on $J^c$ by the graded
product law. The correction is bounded on the fixed joint
test seminorm by the translation formula. This proves (3)
including $O$ empty. The presence of suppressed powers in this
argument does not require uniformity in side before the first
limit.

Let $\mathsf d_V$ be the singleton translation correction.
Linearity and the definition of $G^V$ give
$$
 O_N(V;f)=R^V(f)-G^{\rm ren}(f)
                   -\{\mathsf s^0(R^V(f))-\mathsf d_V(f)\}.
$$
Applying (3) to the empty list shows that the negative brace
is $\omega(O_N(V;f))+O_{D_0,f}(a_N^{1/20})$. In particular
the identity coefficient for an even equation must be kept.
For $c_N^{(1)}(J)$ take the original exponent coefficient
of $V$ and exactly $J$, with its translation correction.
Expand once in $V$, use (2) of [the variations](deletions.md)
on the entire remaining polynomial and (3) on the error.
With $\delta^V$ the same linear combination of variations
as for $R^V$, the result is
$$
\begin{aligned}
 \omega(T_N(V,O)Y)
 &=\omega((\delta^V T_N(O))Y)
   +\omega(O_N(V;f))\omega(T_N(O)Y)\\
 &\quad+\sum_{\substack{\varnothing\ne J\subseteq O\\\mathrm{sublists}}}
   \pm\omega\left((c_N^{(1)}(J)+c_N^G(J)) T_N(O_{J^c})Y\right)
          +O_{D_0,Y,f,O}(a_N^{1/20}).
\end{aligned}                                                      \tag{4}
$$
A term hitting $Y$ is exponentially small by (2), also if
a second deletion hits a near slot. The equation holds for
joint tests by the finite-order Fourier estimate. It controls
the sum of the variation and its subtractions. Neither term
alone is assumed to have a limit. Coinciding measured probes
are not part of (4).

## Matching the two ranks

Take limit points of the $\nu$-planes first at each fixed
side and then on the selected sides. For $O$ empty,
(2) and (3) give the separated equation modulo its mean
for every limit vector. The finite-dimensional evaluation
bounds of [the joint limit](source_limit.md) pass the
identity to these vectors. This holds componentwise in
reference units with the same number multiplying the empty
contribution. Equivalently determine the negative brace on
the reference and subtract it in every sector. Thus all the
planes lie in $\mathcal N$ at the last limit. By
[the reverse inequality](rank.md),
$$
 \dim\mathcal N=\nu,\qquad
 E_q^{-1}B_q^{-1}\mathcal L_{q,r}\mathcal N\longrightarrow
                 \mathcal N^0 .
$$
All choices of the free basis give the same limiting plane.
Each row with nonzero leading vector can be included by linear
extension inside its homogeneous block. The separated identity
continues to hold beside colliding spectators at a distance.
For additional separated measured observations first use
[the joint limit](source_limit.md) with its common conditional
arguments and then integrate the retained identity against
the finite measured coefficients. This last argument does
not put the raw equation beside an incident measured link.

The proof works for each upper weight and for any set of
simple copies closed under dropping an occupied copy from a
monomial. Indeed a contraction, taking a component of the
projection, or applying a single equation can only use
the copies already present, provided that the copies of
the equation itself are counted. Use the dual multiplier in
that same support. In the free relations an equation with
zero coefficient in a support is unnecessary since (2) of
[the free argument](rank.md) decomposes by occupied copies.
For open components keep the transported frames before
averaging. One may use the component orbit of that set
to obtain an invariant space.
