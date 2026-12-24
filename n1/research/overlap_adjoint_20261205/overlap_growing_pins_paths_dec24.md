# Alternating paths for the undivided joint coefficients

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.2, C15, C18. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the kernel (1)](overlap_growing_pins_target_dec24.md),
[lift (1)–(6)](overlap_growing_pins_lift_dec24.md) and
[the original integral (1)–(5)](overlap_growing_pins_integral_dec24.md)
through **92a340c65aaea85459dbcd201174c65285df94f2**.

## 1. All tags in the original order

Write $\theta=(\eta,\chi_b)$ for the column of fine left
tags and retained fields. With $h=b^{-1/2}/c_b$ put
$$
 F=\begin{pmatrix}1\\ -h C'Q_b\end{pmatrix},
 \qquad B_0=\begin{pmatrix}0&0\\0&(C')/c_b\end{pmatrix},
 \qquad
 \mathcal P_M(\theta)=e^{\theta^T B_0\theta/2}
                         \mathcal Z_M(F^T\theta).
$$
Indeed $F^T\theta=\eta+h Q_b^T C'\chi_b$. For zero added
masses, the fine integral with $K_b$ is precisely
$c_b^{6V_b}\mathcal P_\varnothing(\theta)$. In particular
the mixed source term has the sign of
[the original joint formula (5)](all_source_first_lift_envelope.md).
The norm of each row of $F T^{-1/2}$ is uniformly bounded by
lift (4) and $h/\sqrt{t_b}=1/\sqrt{c_b}\le\sqrt3$.

Write $I$ for restriction to $B$, so $I^T I=P_B$, and
$C_B$ for the charge there. Insert the Berezin identity
$$
 1=\frac1{\operatorname{Pf}C_B}\int dy\,
       \exp[(y-I\lambda)^T C_B(y-I\lambda)/2] .
$$
The coordinates of $y$ are ordered as in the fine field
restricted to $B$. The denominator includes its sign even
for odd $|B|$. Integration of $\lambda$ uses $A'$ and the
new source $F^T\theta+I^T C_B y$, giving
$$
 \begin{aligned}
 \mathcal P_M(\theta)
  &=\frac{\operatorname{Pf}A'}{\operatorname{Pf}C_B}
        \int dy\,\exp\!\left[\tfrac12
          \binom{\theta}{y}^{\!T}
          \begin{pmatrix}K&V\\-V^T&W\end{pmatrix}
          \binom{\theta}{y}\right],\\
 K&=B_0+F G F^T,\qquad V=F G I^T C_B,\qquad
 W=C_B-C_B I G I^T C_B .
 \end{aligned}                                                       \tag{1}
$$
Here $G=(A')^{-1}$. At $B=\varnothing$ the auxiliary
Pfaffian and integral are one. At nonempty $B$ the factor
$\operatorname{Pf}A'$ in (1) will cancel locally.

## 2. Deleting visited pairs

Take an even list $J$ of distinct external slots. In the
Pfaffian on $J$ and all the $y$ slots from (1), superimpose
the fixed charge pairing on the latter. Every external vertex
has one matching edge. Every internal vertex has a matching
edge and a charge edge counted separately, even when these
join the same two vertices. A component touching the external
set is either one direct edge or an alternating path between
two external ends visiting distinct charge pairs. No two
paths use a common pair. An internal matching edge of a path
with external ends cannot be a charge edge between mates,
since it would give an isolated doubled edge.

Retain exactly the paths with at least one charge pair,
oriented from the earlier to the later external slot.
Call this family $\mathcal A$, its set of visited pairs $S$
and its external ends $J(\mathcal A)$. The weight of each path
uses the matching entries of $V,-V^T,W-C_B$ in (1).
Charge edges just prescribe the next slot and carry no weight.
Order the paths by their first ends and take the product
along each traversal, denoted $w(\mathcal A)$. The residual
external matching uses just $K$. The unvisited internal
slots, denoted $\bar S$ within $B$, have the full Pfaffian
of $W_{\bar S}$. Indeed a remaining mixed edge would have
produced another retained path.

There is the exact cancellation
$$
 \frac{\operatorname{Pf}A'\operatorname{Pf} W_{\bar S}}
      {\operatorname{Pf}(C_B)_{\bar S}}
  =\operatorname{Pf}(A_M+C P_S).                                    \tag{2}
$$
Here the denominator denotes the Pfaffian of the compression
to all unvisited pairs. Insert the identity from §1 only for
these pairs, starting with $A_M+C P_S$ and no sources.
The fine precision becomes exactly $A'$ and the compressed
auxiliary matrix is $W_{\bar S}$. This proves (2) even when
either side is zero. It did not require a bound on the total
number of rough cells.

Write $\epsilon(\mathcal A)$ for the sign of the permutation
from $J$ followed by all internal slots to the traversals
in the indicated order, then the remaining external slots,
then $\bar S$ in their inherited orders. Within a traversal
the consecutive matching edges occupy positions $(1,2)$,
$(3,4)$ and so on. The Pfaffian expansion gives
$$
 \begin{aligned}
 [\theta_J]\mathcal P_M
   =\sum_{\mathcal A\ \mathrm{path\ families}}
   &\epsilon(\mathcal A) w(\mathcal A)
      \frac{\operatorname{Pf}(C_B)_{\bar S}}{\operatorname{Pf}C_B}
      \operatorname{Pf} K_{J\setminus J(\mathcal A)}\,
      \operatorname{Pf}(A_M+C P_S).
 \end{aligned}                                                       \tag{3}
$$
Both charge Pfaffians have modulus one.
The empty family contributes $p_M \operatorname{Pf}K_J$.
Thus a visit to a rough pair adds a positive mass test on
that pair in the original measure. All other internal cycles
have already been summed **with signs**. Estimating their
absolute expansions separately could cost the entire volume.

## 3. A deterministic bound on open edges

Assign the root to each retained slot and the original site
to a fine or auxiliary slot. Lift (6) and the support of the
trees imply a common bound
$$
       C_7 b^5\exp[-c_7 d(u,v)/b^2]                                 \tag{4}
$$
for entries of $K,V,W-C_B$. Indeed each row of $F$ has
absolute sum at most $C b^{3/2}$, and moves at most $4b$
fine steps. The contact is on a single root. The envelope
can be used on **all** potential auxiliary slots including
those outside $B$, keeping the indicator on visited pairs
in (3). With half its exponent left it has row sums at most
$C_8 b^{13}$ over all three kinds of slots.

For any list $J$ the direct part also satisfies
$$
        |\operatorname{Pf}K_J|\le C_9^{|J|}.                         \tag{5}
$$
Expand the sum of the two skew forms over subsets of $J$.
Use lift (5) and the uniform row bounds for the $G$ part,
and operator norm at most three for the contact. The number
of subset choices is at most $2^{|J|}$. In particular (5)
has no factorial. It concerns the matrix from (1) alone.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
