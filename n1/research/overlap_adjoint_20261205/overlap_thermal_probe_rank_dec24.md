# What a low-rank operator can see in translated descending columns

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C14.1 at C18 and D01. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [centered columns (1)–(3)](overlap_thermal_probe_translates_dec24.md)
at **f14210c2abbd1bbef8dc3f552028ac3908e98766**.
Keep the original mass, law and notation there, including
$\beta^{10000}\le n\le N/32$,
$\delta=\ell^{35}\beta^{-1/2}$ and $\eta=\ell^{53}\beta^{-21/16}$.

For any list of $M\ge1$ distinct origins take the descending
columns $v_\tau$ there with arbitrary deterministic data at
each origin. For **any** field-dependent orthogonal projection
$P$ of rank $r$, suppose
$$
                           \mathbb E_m r/M\le C_0\beta^4/n .
$$
Then
$$
 \boxed{\displaystyle
 \frac1M\sum_{\substack{\tau\\\mathrm{origins}}}
                \mathbb E_m\|P v_\tau\|^2
 \le C\ell^{30}\left[
      \frac{\delta}{1+\log n}+\eta+\beta^{-8}\right].}             \tag{1}
$$
The same projection is tested on every column. It can depend
on every link in the columns. The rank is for the entire list,
without a separate allowance for each residue of the origins.

## 1. Gram matrices on partitions of the origins

For a partition $\mathcal P$ of the origin list let
$G_{\mathcal P}(v)$ be the Gram matrix with entries between
different parts set to zero. For a positive matrix $G$ write
$K_r(G)$ for the sum of its $r$ largest eigenvalues, padded
with zeros. This is the maximum trace against an orthogonal
projection of rank at most $r$, hence increasing in the
positive order and subadditive. It is at most $\operatorname{Tr}G$.
For the single-part partition $\mathcal P_0$,
$$
 \sum_{\substack{\tau\\\mathrm{origins}}}\|P v_\tau\|^2
                          \le K_r(G_{\mathcal P_0}(v))
$$
by the nonzero spectra of the two products of a matrix of
columns and its adjoint.

Consider $\mathbb E K_r(G_{\mathcal P}(v))/M$ uniformly
over all the deterministic data, writing $H(\mathcal P)$ for
this supremum. The rank is the same random integer throughout,
held fixed as a function of the field. The supremum is outside
the expectation. Three facts will be used at each step.

* If the column list is the sum of $a$ lists, its partitioned
  Gram matrix is at most $a$ times the sum of their partitioned
  Gram matrices. This is the squared triangle inequality on
  applying the columns to arbitrary scalars within each part.
* If each part is split into at most $b$ classes, the old
  Gram matrix is bounded above by $b$ times the new one,
  by the same inequality separating the scalars by class.
  Conversely splitting into any number of parts **decreases**
  $K_r$ in the weak sense. Indeed the split is the average
  of conjugations by independent signs constant on the new
  parts. Use convexity and unitary invariance.
* On changing a Gram matrix by a Hermitian matrix $E$,
  the increase in $K_r$ is at most $\sqrt r\,\|E\|_{\rm HS}$
  by the maximum trace formula. The expected cost is at
  most $(\mathbb E r)^{1/2}(\mathbb E\|E\|_{\rm HS}^2)^{1/2}$,
  with no independence assumption.

## 2. Splitting the transverse coordinates

Let $q_j$ be the largest power of three at most $n^{j/8}$,
$0\le j\le7$. Then $q_0=1$, $q_{j-1}\mid q_j$ and
$q_j/q_{j-1}\le3n^{1/8}$. At step $1\le j\le7$
suppose that in each part of $\mathcal P$ all four coordinates
of origins agree modulo $q_{j-1}$. Fix an axis $\mu$.
Refine $\mathcal P$ to $\mathcal Q$ by equality modulo $q_j$
in the **three other** coordinates. We prove
$$
 H(\mathcal P)\le C\ell^2\left[
             H(\mathcal Q)+\frac{\delta}{1+\log n}
                                   +\eta+\beta^{-8}\right].         \tag{2}
$$

Use centered columns with $q=q_j$, any $\nu\ne\mu$,
and $J=\lceil60\log\beta\rceil$. First split $v$ as
the $J$ successful lists and the unsuccessful list.
The unsuccessful partitioned trace divided by $M$ costs
at most $\beta^{-8}$. For one successful list $v_{\bullet,l}$
of width $h=3q_j27^l$, refine inside each part by the bounded
number of classes in that proof. Call the refinement
$\mathcal P'$ and the same refinement of $\mathcal Q$
by those classes $\mathcal Q'$. The second fact above
costs a fixed factor for $\mathcal P'$.

On each class use the centered list $w$, initially against
$\mathcal P'$. The total expected trace of the Gram matrix
of the errors divided by $M$ costs at most
$C(\delta/(1+\log n)+\eta)$ by centered columns (2).
Apply the first fact with two lists. For the centered list
bound $E=G_{\mathcal P'}(w)-G_{\mathcal Q'}(w)$.
Each entry of $E$ retained from a class has squared mean
at most $C(h/n)^4$, since it differs in some transverse
coordinate modulo $q_j$. There are at most
$C(n/q_{j-1})^4$ possibly nonzero entries per row. Indeed
the two cells must intersect and their origins are congruent
in all four coordinates modulo $q_{j-1}$. This counts points
in four cyclic intervals of length at most $2n+1$. Hence
$$
 \begin{aligned}
 \frac1M\mathbb E\|E\|_{\rm HS}^2
        &\le C(h/q_{j-1})^4\le C\beta^{820}n^{1/2},\\
 \frac1M\mathbb E\left[\sqrt r\,\|E\|_{\rm HS}\right]
        &\le C\beta^{412} n^{-1/4}\le C\beta^{-8}.
 \end{aligned}                                                       \tag{3}
$$
Independent choices of phase and orders may be made on
different classes. The bound is used on their direct sum,
so there is only one rank factor in (3).

In $G_{\mathcal Q'}(w)$ return to $v_{\bullet,l}$ by the
first fact with two lists, charging the same squared error
trace once more. The resulting $K_r$ is bounded by that for
$\mathcal Q$ on this **restricted** list, by the sign average.
This is at most $M H(\mathcal Q)$ after expectation, since
the site restrictions are deterministic and preserve the
site bounds. No comparison in positive order between a
masked column and its original is needed. Summing the
$J$ costs and paying $J+1$ for the first split gives (2).

## 3. All four residues and the last count

Apply (2) successively with two different axes at a fixed
$j$. The initial congruence still holds at the second
application. After these two splits all four coordinates
agree modulo $q_j$. Repeat for $j=1,\ldots,7$, starting
with $\mathcal P_0$. In the final partition each Gram row
has at most $C(n/q_7)^4\le C n^{1/2}$ possibly nonzero
entries, of modulus at most one. Thus the final operator
norm is at most $C n^{1/2}$ and
$$
                   H(\mathcal P_{\rm final})
              \le C n^{1/2}\mathbb E_m r/M
              \le C'\beta^4 n^{-1/2}\le C''\beta^{-8}.
$$
Fourteen applications of (2) cost at most $C\ell^{28}$.
This proves (1) with room in the logarithm. In particular
a pair of cells in the same residue class at one step
is not treated as having independent last rotations at
that step.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
