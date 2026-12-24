# The original retained logarithm with summable free centers

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C15 and C17. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [mixing (1)–(4)](overlap_neutral_decay_mixing_dec24.md)
through **f4af9b204fe6d0776820957e179957f89fa29e07**.
Assume [target (1)–(3)](overlap_neutral_decay_target_dec24.md).
Use the descending frames and the original body throughout.
All tests here are functions of the hard and coarse links,
independent of the nonroot Haar frames.

## 1. A centered bound with a growing moment order

For the matrix $B$ in [changes (3)](overlap_neutral_decay_changes_dec24.md)
and any pair of slots $u,v$,
$$
 \boxed{\displaystyle
        \|B_{uv}-E_c B_{uv}\|_l\le
                  C l b^8/\sqrt\beta,\qquad 1\le l\le\beta^{1/64}.} \tag{1}
$$
The norm is in the full body law, allowing real $l$.
By Jensen it suffices to bound the difference of two
conditionally independent copies. Use [the paired data](overlap_neutral_decay_freeze_dec24.md)
and fix also the signs. On each remaining product of balls,
the Euclidean gradient of the entry has length at most $C b^4$
by changes (3), the count of at most $3b^4$ links per
cell and the fixed exponential rate. By [balls §1](overlap_neutral_decay_balls_dec24.md)
the variance constant is at most $C b^8/\beta$. A real part
$H$ of the entry centered at its ball mean therefore has
$\|H\|_2\le C b^8/\sqrt\beta$ there. For $l\ge2$ apply
the variance inequality to $|H|^{l/2}$, using a smooth
approximation at zero if needed. This gives
$$
  \|H\|_l^l\le \|H\|_{l/2}^l+
                C l^2 b^{16}\beta^{-1}\|H\|_l^{l-2}.
$$
Divide by $\|H\|_l^{l-2}$ when positive and use monotonicity.
Iteration down to order two gives the claimed cost for
each centered real or imaginary part, uniformly in the data.

For the difference of the two means, sum the single swaps
of balls (4) over all components. With $T$ the two ends
in cell coordinates and $d=d_b$, the result in absolute
value is bounded by
$$
 C b^{18}
     \sum_{\substack{Y\in T,\ X\ \mathrm{frozen}\\
                             \mathrm{ends\ and\ cells}}}
                             e^{-c d(X,Y)/b^8}.
$$
Use [freeze (2)](overlap_neutral_decay_freeze_dec24.md) with
one cell and the triangle inequality in $L^l$. This costs
$C b^{50}\exp(-c\lceil\beta^{1/32}\rceil/l)$, absorbed
in (1). All unbounded inverse entries have been avoided.

## 2. A spatial bound at all degrees

Let $J$ be an ordered list of $n=2r\ge2$ distinct retained
slots, $D_*$ the diameter of their cells in $d$, and write
$$
    W_J=[\chi_{b,J}]\log E_c\exp(\chi_b^T B\chi_b/2).
$$
With $p$ a fixed finite norm index at least one, in the
coarse marginal we have
$$
 \boxed{\begin{aligned}
 \|W_J\|_p&\le C_p C^n n!\,e^{-c_p D_*/(n b^8)},\\
 \|W_J\|_p&\le C^n n!\,(r p b^8/\sqrt\beta)^r
                    &&(r\ge2,\ rp\le\beta^{1/64}).
 \end{aligned}}                                                       \tag{2}
$$
For a perfect matching of the ordered slots use the exterior
sign of the list of paired slots, earlier slot first within
each pair. With $F_i$ the corresponding entries of $B$,
the signed contribution is the conditional cumulant
$$
 \operatorname{cum}_c(F_1,\ldots,F_r)=
     \sum_{\pi\ \mathrm{set\ partitions}}
         (-1)^{|\pi|-1}(|\pi|-1)!
            \prod_{A\in\pi\ \mathrm{blocks}}E_c
                     \prod_{i\in A\ \mathrm{pair\ labels}}F_i.
                                                                    \tag{3}
$$
This follows by expanding the logarithm using the commuting
even monomials. The sum of absolute partition multipliers
is at most $2^{r-1}r!$ by ordering blocks and encoding them
by a permutation and cuts. There are $n!/(2^r r!)$ matchings.

For $r\ge2$ replacing each $F_i$ by $F_i-E_c F_i$ preserves
(3), since a conditional constant adds just a linear term
to the logarithm of the moment series. For a block of size
$s$ use the $L^{rp/s}$ norm of its conditional moment.
Jensen and Hölder bound it by the product of the $s$ full
$L^{rp}$ norms. Hölder across blocks and (1) give the
second line of (2).

For the first line use $\|B\|\le6$ when $D_*=0$. Otherwise
join slots at distances strictly less than $D_*/n$. This
graph is disconnected, since a simple path has at most
$n-1$ edges. Separate one component from all others.
If a matched pair crosses the separation then
$$
                  E|B_{uv}|\le C e^{-c d(u,v)}
$$
by [locality (1)](overlap_growing_pins_locality_dec24.md)
with two retained ends. The assigned fine distance of
their roots is $b d(u,v)$. Bound all other factors by
six and interpolate with the uniform bound for this
one entry. This gives $C^r e^{-c D_*/(np)}$ per product
of moments in (3), before the multiplier.

If no pair crosses, there are entries on both sides.
Replace every block moment by the product of its two
restricted moments, using one for an empty list.
After this replacement (3) is zero by the logarithm
of the product of the two conditional moment series.
Telescope the replacements. Each changed block with
both sides present costs by [mixing (4)](overlap_neutral_decay_mixing_dec24.md)
at most
$$
     C_p C^{|A|} n^2 (b^{20}/\beta)
                            e^{-c_p D_*/(n b^8)}
$$
in $L^p$. Use the uniform bounds for the other blocks,
at most $r$ replacements and $b^{20}/\beta\le1$.
The counts after (3) now give (2), absorbing polynomial
factors in $C^n$. The separation is a statement about
the whole list, even when the minimum pairing distance
is zero.

At degree four the exact coefficient is
$$
   W_{1234}=\operatorname{Cov}_c(B_{12},B_{34})
      -\operatorname{Cov}_c(B_{13},B_{24})
      +\operatorname{Cov}_c(B_{14},B_{23}) .
$$
In particular for a fixed matching the covariance decays
by mixing (4) between its two pairs. The estimates for
crossing matchings include the individual long entries.

## 3. Summing over the remaining slots

Write $q_{\rm ref}$ for the retained restriction of
[the transported quadratic](overlap_growing_pins_reference_dec24.md),
blob **9c18b6b1bc5729372f93fd81f3597a697c107f07**,
and $\varepsilon=\beta^{-\kappa/12}$ there.
Use $\widehat W_J=W_J-[\chi_{b,J}]q_{\rm ref}$.
With the first slot $u$ fixed, sum over all increasing
lists $J'$ of $n-1$ other slots, setting $J=(u,J')$.
For sufficiently small $c_p>0$ the following bounds hold
uniformly in $u$ and in all the periods:
$$
 \boxed{\begin{aligned}
 \sum_{J'\ \mathrm{slot\ lists}}
     e^{c_p D_*/(n b^8)}\|\widehat W_J\|_p
  &\le C_p\varepsilon^{2/p} &&(n=2),\\
 \sum_{J'\ \mathrm{slot\ lists}}
     e^{c_p D_*/(n b^8)}\|\widehat W_J\|_p
  &\le (C_p n^{10} b^{34}\beta^{-1/8})^n
       &&(4\le n,\ rp\le\beta^{1/64}).
 \end{aligned}}                                                       \tag{4}
$$
For the first line interpolate
[output (3)](overlap_growing_pins_output_dec24.md)
at $n=2$, where the coefficient of the logarithm equals
that of the scalar-one polynomial. Its rate in $d$ is
independent of $b$. There are twelve slots per cell.

For the second line take the geometric mean of the two
bounds in (2). The factorial divided by $(n-1)!$ leaves
$n$ upon passing to ordered free slots. Use
$$
    (n-1)D_*\ge
       \sum_{v\in J'\ \mathrm{slots}}d(u,v),\qquad
    \sum_{v\ \mathrm{slots}} e^{-c_p d(u,v)/(n^2 b^8)}
                          \le C_p n^8 b^{32}.
$$
Each power of $rp b^8/\sqrt\beta$ contributes a fourth
root per slot. These factors give (4).
In particular at any fixed $p$ the higher-degree right
side is at most $(C_p\beta^{-1/10})^n$ through
$n\le\beta^{1/1000}$, using $\kappa<1/320$.
The sums over these degrees at any fixed per-slot radius,
and then over all the widths of target (1), tend to zero.
There are at most $C(1+\log\beta)$ widths.

One can also retain every degree at a small **total**
radius. By taking the geometric mean of (2), first line,
and output (4) for $n\ge4$, and using the quadratic estimate
above, one obtains
$$
    \|\widehat W_J\|_p\le
          C_p C^n n!\,\varepsilon^{1/p}
                             e^{-c_p D_*/(n b^8)}.                   \tag{5}
$$
For nonnegative radii on the slots of sum $R$, the sum of
the products of radii over increasing lists of size $n$ is
at most $R^n/n!$. With $CR<1$, (5) is summable with the
displayed distance weight removed from its right and placed
on the left. This test differs from (4), which allows
arbitrary free centers without a total-radius constraint.

The constants in (4) are for the coefficients after the
actual hard integral, before the final Berezin integral in
the retained variables. Equation (5) does not extend the
free-center sum in (4) to arbitrary degrees. Neither test
includes the whole physical range $ab$ of order one or
the physical vacuum denominator.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
