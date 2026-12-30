# One column observed after two ordinary solves

For the fourth-power filter write $S=A_m^*A_m$ in the physical ordered basis. Define

$$R_t=t^2(S+t^2 I)^{-1},\qquad L_t(j)=\sum_i|(R_t^2)_{ij}|^2.$$

This reads the squared norm of the vector obtained by applying the same filter twice to a single coordinate vector $e_j$. Both systems can be solved with a positive mass. [The exact mass change](WardGramShifted.lean) is

$$S+t^2I=(1+t^2)\, A_s^*A_s,\qquad
 s=\sqrt{\frac{m^2+t^2}{1+t^2}}>0.$$

The gauge weight is still $g_\beta\rho_t$ with $\rho_t$ formed from $A_m$. There is no determinant of $A_s$ substituted into the measure.

## Two-sided trace estimate

By [the resolvent identity](WardGramResolvent.lean) and [the sum of squared entries](WardGramFourth.lean),

$$\sum_j L_t(j)=\sum_i\left(\frac{t^2}{\sigma_i^2+t^2}\right)^4
 \le h_t\le 8\sum_j L_t(j).$$

The last step [uses only](WardGramSandwich.lean)
$x^4+y^4\le(x+y)^4\le8(x^4+y^4)$ for $x,y\ge0$. The upper factor eight is attained at $x=y>0$. [The one-column observable](WardGramColumn.lean) includes its gauge and determinant weights and is integrable at positive threshold. In particular both sides can be handled without measurable choices of eigenvectors.

## Physical source test

Choose $r>0$ integral. At every $t=a y^r$ with $0<y\leq1$ suppose

$$\int g_\beta\rho_t L_t(j)\le C_* a^4 y Z_t
       \qquad\text{for every slot } j. \tag{1}$$

Summing $12n^4$ slots gives $M_t\le96 C_*(na)^4 y Z_t$ by [`per_slot`](WardGramOneSite.lean). Hence if the physical volume satisfies $(na)^4\le B V$, where $V$ counts cells, the [profile](WardGramSlotSource.lean) holds with $D=96 C_*B V$. For the allowed linear words [the base of the exponential](WardGramCells.lean) is at most

$$e^{48r C_* B}L^{k_0}.$$

A bound on the sum instead of every slot suffices by [`column_moment`](WardGramOneSite.lean). For example one can sum over the twelve components of a site before taking any maximum. One can also pass directly through [the first moment](profile.md) at a different positive integer order.

The test in (1) is a positive gauge average of one fixed operator. Even flat connections obstruct attempts to require the same small right side for the unweighted column **at every configuration**. See [the explicit example](free.md).
