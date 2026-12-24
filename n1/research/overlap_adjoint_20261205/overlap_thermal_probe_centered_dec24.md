# One conditional average for the entire descent at physical mass

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.1 at C18 and D01. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the true slab response (1)](overlap_thermal_probe_response_dec24.md)
through **bc1543580f528a59c338f8772ccadc2867130960** and
[the nested tests](overlap_thermal_probe_levels_dec24.md).
Keep $e^{-B\beta}\le m\le e^{-b_0\beta}$ and
$t=m/\sqrt{1-m^2}$. The full matrix $Y$ is any of the
choices in response (1). Neither its height nor the original
measure is changed during the descent.

## 1. A strip with arbitrary exterior coefficients

In one axis fix $L=\lceil\beta\ell^2\rceil$ consecutive
bond starts and one transverse parity. Here $X_i$ denotes all
$L$ axial bonds on line $i$ of that parity, $X$ their union
and $W$ every other link. Write $p=N^3/2$ for the number of
these lines. Use an arbitrary fixed order of the lines and
denote by $X_{<i}$ the earlier lines. With $R_i$ the ordered
adjoint product on $X_i$, use
$$
                    M_i=\mathbb E_m(R_i\mid W,X_{<i}).
$$
Use the same order at all levels. Transposes of both matrices
are allowed. All spin signs can be placed outside this product.

For each line let $B_i(W)$ be a matrix on the fine field
depending only on the exterior. Suppose
$\sum_i\mathbb E_m\|B_i\|_{\rm HS}^2\le p H$. For any one entry
of $R_i$ write $r_i$ for its value and $q_i$ for the same
entry of $M_i$. Then
$$
 \boxed{\displaystyle
 \left|\frac1p\mathbb E_m\operatorname{Tr}
          \left[Y\sum_{\substack{i\\\mathrm{lines}}}
                              (r_i-q_i)B_i\right]\right|
            \le C\sqrt H\,\ell^{53/2}\beta^{-21/32}.}              \tag{1}
$$
The entry may vary with $i$. Indeed at fixed $W$ draw $X'$
independently from the actual conditional law.
For $Y'=Y(W,X')$ the same expression is zero, by conditional
centering. The terms $(r_i-q_i)B_i$ are orthogonal in squared
Hilbert–Schmidt mean. Condition the later term on the earlier
lines and $W$. The conditional variance of each $r_i$ is at
most one. Thus their sum has expected squared norm at most
$pH$. Use trace Cauchy–Schwarz on the difference and
response (1), with $N^3=2p$. This proves (1) without a cost
depending on the rank of the full spectral matrix.

There is a separate estimate on the conditional means,
$$
 \frac1p\sum_{\substack{i\\\mathrm{lines}}}\mathbb E_m\|M_i\|_{\rm HS}^2
                    \le C\ell^{40}\beta^{-1/8}.                    \tag{2}
$$
In [passage §§1, 3](overlap_thermal_probe_passage_dec24.md)
omit the additional Gaussian. By its gauge entropy estimate
and the chain rule the sum of the conditional divergences
from the pure line laws at fixed $W$ is at most
$C p\ell^{40}\beta^{-1/8}$. Pinsker's inequality for the
nine bounded entries controls the sum of squared changes of
means. The squared pure means cost at most
$C(e^{-cL/\beta}+1/\beta)$ per line by the good staple test.
This proves (2). In (1) no use of (2) is necessary.

## 2. All sibling pairs at the same transverse array

Take $b/u=3^j$, $u\ge4L$, $b\le N/32$. For each of
$d=u,3u,\ldots,b/3$ use the ordered pairs of distinct
width-$d$ children in a common width-$3d$ parent. Use
their four-coordinate digits as in levels §1.
For each ordered pair of digits choose the first unequal
axis. If necessary interchange the columns, conjugating the
pairing and using $Y^\dagger$, so the first digit there
is larger. Call that digit $l$. Delete the last $L$ layers
of the smaller child in this axis for this comparison only.

Translate the last $L$ bonds before coordinate $ld$,
relative to the parent, to the prescribed strip. Translate
their transverse line to $i$. In these translated coordinates
the larger branch uses exactly $R_i$ once, in one orientation,
and no other bond of $X$. The shorter branch stops before
the entire strip. Indeed the earlier runs parallel to this
axis stop at or below $(l-1)d$, and subsequent ones on the
larger branch start at or above $ld$. The lifts fit inside
one original $b$ cell, so there is no second passage by
periodicity. Restore the seam by the unitary sign change
on the fine field. Prescribed spin signs at the root
may be included in the data. The translated expectation
is identical for each $i$.

Define $Z^{\rm cond}_{b,u}(Y)$ to be the following sum
of scalar expectations. Use exactly the sibling terms of
$Z_b(Y)-Z_u(Y)$, with the indicated deletion. After each
translation replace the specified occurrence of $R_i$ by
$M_i$, leaving $Y$ and every other link unchanged. Average
over $i$ and sum the results, undoing the conjugation for
interchanged columns. This definition involves only the
original integral. Then
$$
 \boxed{\displaystyle
  |Z_b(Y)-Z_u(Y)-Z^{\rm cond}_{b,u}(Y)|
     \le C\left(\sqrt{L/u}+\sqrt j\,\ell^{53/2}\beta^{-21/32}\right).}
                                                                         \tag{3}
$$
As $j\le C\beta$, the second cost is at most
$C\ell^{53/2}\beta^{-5/32}$ even at a fixed positive physical
width and polynomial $u$. With $u$ the least ternary power
at least $\beta^{5/4}$ the whole bound tends to zero.

To prove (3), hold the digit pair fixed across all levels.
The removed layers cost at most $C\sqrt{L/d}$ per level,
by the two column norms and contraction, hence $C\sqrt{L/u}$
in total. Expand the designated rotation in its nine matrix
units. After factoring out $(d/b)^4$, each coefficient
against $Y$ is the trace against an outer product of two
columns supported on the respective translated children.
Each has site norm at most $d^{-2}$, counting norm at most
one, and depends only on $W$. There are $(b/(3d))^4$ parents,
so the overall coefficient at this level is $1/81$ times
the arithmetic mean over parents. The translation is done
inside each individual expectation before summing them.
This does not suppose that the translated readings have the
original joint distribution.

For each $i$ and entry take $B_i$ to be the sum of these
averages including $1/81$. At two widths $d\le d'$ any two
columns of the indicated sizes have absolute inner product
at most $d^4d^{-2}(d')^{-2}=(d/d')^2$, irrespective of
relative position and exterior field. Pairing two outer
products costs at most $(d/d')^4$. The same bound holds
for their averages. Consequently
$$
 \|B_i\|_{\rm HS}^2\le
       81^{-2}\sum_{\substack{0\le k,n<j\\\mathrm{level\ pairs}}}
                                   3^{-4|k-n|}\le Cj .
$$
Use (1) once per entry and digit pair to obtain (3).

## 3. What this leaves in the ordinary coefficients

For $Y=B_t$ and identical data, the site trace bound
[levels (2)](overlap_thermal_probe_levels_dec24.md) still
gives $0\le Z_u(B_t)\le C u^4\ell^2\beta^{-3-1/100000}$.
Its right hand side need not be small at the widths in (3).
In contrast to levels (1), the total error from moving the
operator against the centered products now vanishes for
the whole descent. Two terms remain. The first is the
positive width-$u$ reading. The second is the signed sum
$Z^{\rm cond}_{b,u}(B_t)$. Applying (2) term by term to
the second would still cost $Cj\ell^{20}\beta^{-1/16}$.
The matrices $M_i$ are conditional means in the fermionic
law and cannot be discarded as pure-gauge averages.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
