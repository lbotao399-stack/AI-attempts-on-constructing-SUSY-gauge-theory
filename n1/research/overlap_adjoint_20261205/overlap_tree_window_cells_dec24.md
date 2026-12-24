# Reducing the descending paths to cells of logarithmically growing width

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.1 at C18 and D01. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the physical law and cells](overlap_tree_window_target_dec24.md)
and [the resolvent response (5)](overlap_tree_window_response_dec24.md)
at **5c7b20f7b467d657a95d4cd8a1f96e946dc42125**.

## 1. Cell reduction

Keep $L=\lceil\beta^{17/16}\rceil$, $t=1/(L\beta^{1/256})$,
$B_t=t^2/(|D|^2+t^2)$ and $\ell=1+\log\beta$.
Take $w_0$ the least power of three at least $L+2$,
$J=\lfloor\log_9(\beta^{1/512})\rfloor$ and $w=9^J w_0$.
Then $w\le C\beta^{17/16+1/512}$, $tw\le C\beta^{-1/512}$.
Use any two prescribed cells of widths $b,b'$ as in the
target on the same nested grid. They may coincide.
For $v$ use the descending signed adjoint path in its cell
acting on deterministic spin-color data of norm at most
$b^{-2}$ at each site, zero outside. Use $b'$ and the second
cell for the column $v'$. Write $v_Y,v'_Y$ for restrictions to
a width-$w$ cell $Y$ of the common grid, extended by zero.
All norms below are counting norms. Then
$$
 \boxed{\displaystyle
 \left|\mathbb E_m\langle v,B_t v'\rangle-
     \sum_{\substack{Y\ \mathrm{cells}}}
          \mathbb E_m\langle v_Y,B_t v'_Y\rangle\right|
                      \le C\beta^{-1/512}.}                         \tag{1}
$$
There is no regularity assumption on the site data.
The absolute value is after integration.

### Long distances

For site sets $E,F$ of graph distance $r$ the full physical
matrix satisfies
$$
                  \|\mathbf1_E B_t\mathbf1_F\|\le C e^{-c t r}.       \tag{2}
$$
Indeed $A=\Gamma D$ has exponential kernel decay by the gap
and binomial series in [projection §2](overlap_thermal_rows_projection_dec23.md).
Conjugating by the exponential of $ct$ times distance to $F$
costs at most $Cct$ in operator norm by the row and column
sums, using $|e^s-1|\le |s|e^{|s|}$. Choose $c$ so this
cost is at most $t/2$. The two conjugated resolvents at
$\pm\mathrm i t$ have norm at most $2/t$. Removing the
weights proves (2).

Pairs of cells at distance at least $\ell^2/t$ contribute
less than every inverse power of $\beta$ in (1).
For each $Y$ the sum of the bounds (2) on these cells is
at most $C e^{-c\ell^2/2}(1+1/(tw))^4$ by counting
cells in doubling balls or by summing the radial exponential.
The same column estimate holds. Apply Cauchy–Schwarz to the
matrix of bounds against the two lists of cell norms,
each with squared sum at most one. The number of remaining
cells for each row or column is at most
$$
       C(1+\ell^2/(tw))^4\le C'\ell^8\beta^{4/256}.                 \tag{3}
$$

### Short distances between different cells

Use [the paired ternary places §§2–3](overlap_polynomial_rank_dec13.md),
blob **bd0fa872a77c65f6248e49812027060c6e28bc6b**, only for
the exact path geometry. Each $Y$ contains $9^{4J}$ cells of
width $w_0$. Starting with the lowest pair of places above
$w_0$, read the $J$ offsets in $\{0,\ldots,8\}^4$. Call a
small cell exceptional if all its offsets have at most one
nonzero coordinate. There are $1+4\cdot8=33$ such choices
per pair. Deleting these small cells from $v$ costs in norm
at most
$$
   (33/9^4)^{J/2}\le C\beta^{-1/512},
$$
since $33<9^2$ and all the outer cells are complete unions
of width-$w$ cells. Both $B_t$ and its block diagonal are
contractions, so the two sides together cost at most twice
this error. There is no multiplication by (3) on that deletion.

For each retained small cell $I$ of $Y$ use any pair having
at least two nonzero coordinates. Write $d=9^k w_0$ for the
width just below this pair and $j$ for its four-coordinate
offset in the width-$9d$ parent. On the two actual ternary
steps to $jd$ take the last nonempty run, of direction $\mu$.
Its last $d$ bonds have starts at longitudinal positions
$[(j_\mu-1)d,j_\mu d)$ relative to that parent. All transverse
coordinates are the final ones, at least one nonzero modulo
$9d$. Select a fixed internal interval of $L$ bonds there.
Every path to $I$ uses this whole interval once.

For another width-$w$ cell $Z\ne Y$, no path to a site
of $Z$ in the second family can use any selected bond.
Above width $w$ its axial bonds have all transverse coordinates
equal to the grid origin modulo $w$, hence also modulo $9d$.
Below and including the paths from the width-$w$ corner
to the sites they stay inside $Z$, while the selected interval
lies in $Y$. These facts apply across the seam since all the
grid widths divide the period. For each $I$ the free parity
in the rotation calculation can be chosen to include that
line. The estimator is always integrated under the original
law, so different intervals may be used for different terms.

By resolvent response (5) the absolute integrated reading
between $v_I$ and $v'_Z$ is bounded by
$C\ell^{20}\beta^{-7/256}\|v_I\|\|v'_Z\|$.
Within $Y$ the sum of the $\|v_I\|$ is at most
$9^{2J}\|v_Y\|\le\beta^{2/512}\|v_Y\|$.
Apply (3) and Cauchy–Schwarz as for long distances.
The resulting total is bounded by
$$
       C\ell^{28}\beta^{(-7+4)/256+2/512}
               =C\ell^{28}\beta^{-1/128}\le C'\beta^{-1/512}.
$$
This proves (1).

## 2. The diagonal that remains

Use the normalized trace over the twelve spin and color slots.
For a width $d$ write
$$
 X_d(t)=\frac1{12}\,\mathbb E_m\operatorname{Tr}
        \big[Q_d^{\rm cell} B_t (Q_d^{\rm cell})^\dagger\big].
$$
Here $Q_w^{\rm cell}$ uses the same construction even though
$w$ is below the tested physical width. The common law is
translation invariant with the seam restored. On a subcell
$Y$ the original row is $(w/b)^2$ times its full width-$w$
row with an upper orthogonal transport at the output.
That transport cancels inside the trace for each field.
The $(b/w)^4$ cells exactly cancel the squared coefficients.
Consequently (1) gives, uniformly in $b$ and $m$,
$$
                  \boxed{|X_b(t)-X_w(t)|\le C\beta^{-1/512}.}       \tag{4}
$$
This uses the original kernel also inside the smaller cells.
It imposes no boundary conditions on their faces. The size of
$X_w(t)$ still requires a separate estimate.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
