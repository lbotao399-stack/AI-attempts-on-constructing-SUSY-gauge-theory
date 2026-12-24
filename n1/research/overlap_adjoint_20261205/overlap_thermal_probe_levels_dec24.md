# Sibling cells at arbitrary depth of the descending mean

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.1, C18 and D01. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Keep [the law (1)](overlap_thermal_probe_target_dec24.md)
and [one passage (1)–(5)](overlap_thermal_probe_passage_dec24.md)
at **409b75472323b706aff2cdb62360bde6af79547f**.

## 1. From one parent to all ancestors

Use two columns $v,w$ from the same ternary cell of side $b$,
with the two prescribed arrays bounded as in the target.
Thus both counting norms are at most one. Multiplying an array by
a fixed spin matrix or inserting site cutoffs is allowed.
On a width-$u$ subcell $I$ write $v_I$ for the restriction,
keeping the transport **all the way** to the root. For
$L=\lceil\beta\ell^2\rceil$, $L+2\le u\le b$ and $b/u=3^j$ let
$$
 Z_u(Y)=\sum_{\substack{I\subseteq\text{root cell}\\
                         \text{width-}u\text{ cells}}}
                 \mathbb E_m\langle v_I,Y w_I\rangle .
$$
Here $Y$ is either $T=t(A-\mathrm i t)^{-1}$, either of
its Hermitian parts or, on the mass range in passage (5),
$mD_m^{-1}$. Use $e^{-B\beta}\le t\le\beta^{-1}$.
For all such heights, uniformly over the cells, arrays and
allowed masses,
$$
 \boxed{\displaystyle
 |Z_b(Y)-Z_u(Y)|\le C_B\left(j\ell^{21}\beta^{-1/16}
                                    +\sqrt{L/u}\right).}                  \tag{1}
$$
The height and law stay fixed over the entire sum. For example
$j\le\beta^{1/20}$ and $u\ge L\beta^{1/40}$ cost at most $C_B\ell^{21}\beta^{-1/80}$.

At one step take any parent of width $3d$ and two distinct
children of width $d\ge u$. Their digit vectors differ along
an axis $\mu$. Denote the larger digit there by $i$ and the
smaller by $i'$. Measured from the parent, the path to every
site of the first child traverses the axial bonds from
$(i-1)d$ to $id$ along the same transverse line. The
transverse coordinates are fixed by the higher digits and
the earlier axes of this digit. On the other child **the final
coordinate itself** is at most $(i'+1)d-1\le id-1$.
If $i'=i-1$ this last inequality alone does not exclude the
last $L$ bonds. The path to the second child can still use
them in its lower digits. We treat this boundary explicitly.

For either member of the pair remove from the smaller-digit
child just its last $L$ axial layers in the coordinate in
question. All surviving paths there end before the last
$L$ bonds. Their ancestors before the parent also lie below
the interval, by monotonicity in the lift. The larger-digit
child uses it exactly once. There is no wrap back to this
interval since $b\le N/32$. Thus passage (1) applies with
$q\le C\ell$, using $Y^\dagger$ on interchanging the columns.
The same estimate for the adjoint follows by the two Hermitian
parts or passage (5) with the spin matrix on the other side.

For each ordered pair the two counting norms are at most
$(d/b)^2$ apiece. The omitted restriction has norm at most
$(d/b)^2\sqrt{L/d}$, and the full test has operator norm
at most one. Multiply the resulting bound by at most
$81\cdot80$ ordered pairs per parent and $(b/(3d))^4$
parents. This proves
$$
 |Z_{3d}(Y)-Z_d(Y)|
           \le C_B\big(\ell^{21}\beta^{-1/16}+\sqrt{L/d}\big).
$$
Summing at $d=u,3u,\ldots,b/3$ proves (1) by the geometric
sum of the second errors. The sum of the first errors
still need not vanish if $j$ is proportional to $\beta$.

## 2. A rank comparison and the difference of the two lengths

For $Y=B_t$ use positivity. If $0<\delta$ is fixed and
$0\le m,t\le N^{-\delta}$ with $t>0$, the exponential count
[at the actual mass (3)](overlap_scale_sources_dec22.md),
blob **c54c5084872eaafc2c6c740c82cc9ef74b60fae9**, gives
$$
 \frac1V\mathbb E_m\operatorname{Tr} B_t
 \le \frac1V\mathbb E_m
                 \operatorname{rank}\mathbf1_{[0,N^{-\delta/2}]}(|D|)
              +12N^{-\delta}
 \le C_\delta\ell^2\beta^{-3-1/100000}.
$$
Use that result with $\delta/2$ and Jensen.
Consequently for $v=w$ and **any** ternary divisor $u$ of $b$,
$$
 \boxed{\displaystyle
  0\le Z_u(B_t)\le
          \min(1,C_\delta u^4\ell^2\beta^{-3-1/100000}).}           \tag{2}
$$
Indeed in each cell the block is positive and the norm squared
of the tested column is at most $(u/b)^4$. Bound the block norm
by its trace and translate the site diagonal with the seam
restored. There are exactly $(b/u)^4$ cells. The resulting
bound holds with no independence of any rotation or data from
the low matrix, provided the column bound holds pointwise.
For two columns use Cauchy–Schwarz with this same positive matrix.

Thus (2) tends to zero up to $u\le\beta^{3/4}$, whereas
(1) stops at $u\ge L+2$. In particular evaluating (2)
at the latter width need not improve the bound one.
There is a separate issue of the number of levels in (1).

For constant unit spin-color inputs, sum $Z_u(B_t)$ over an
orthonormal basis and divide by twelve. The result is exactly
$$
 X_u(t)=\frac1{12}\mathbb E_m\operatorname{Tr}
            [Q_u^{\rm cell} B_t (Q_u^{\rm cell})^\dagger]
$$
by cancellation of the common transport above each subcell
inside its trace and translation. This works without averaging
the root position in the original integral. With arbitrary
profiles the subcell quadratic forms must be kept.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
