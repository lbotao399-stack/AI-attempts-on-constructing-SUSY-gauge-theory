# Simultaneous local inverse tests at zero mass

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C15 and C17. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [the original body (1)–(3)](overlap_neutral_decay_target_dec24.md)
at **830c04d72c2eebf8fda6fb41e3fdb30e8b55aa49**.
The present proof also works up to $b\le\beta^{\kappa/4}$.
All distances in the proof except the fine pairing distance
$D$ are $d_b$. Entry subscripts denote ordinary matrix labels.
Sites and slots use their containing cell.

## 1. A fractional moment of a different minor

On $p>0$ write $G=(CL_b)^{-1}$. For any list $S$ of even
size $n$ the [undivided bound (1)](overlap_growing_pins_locality_dec24.md),
blob **0292f874ea34a1e1783e3b92899875f56ae29c69**,
implies
$$
              E|\operatorname{Pf}G_S|\le C^n e^{-cD(S)/b}.           \tag{1}
$$
Indeed restrict the original coefficient integral to $p>0$
and use the fine tags alone. Repeated slots give zero.
This argument does not divide the missing part of an
undivided coefficient by its zero body.

Take ordered lists $I,J$ with $l$ slots each. In the combined
list, with copies kept separately, expand
$$
 (-1)^{l(l-1)/2}\det G_{I,J}
 =\operatorname{Pf}\!\left[
 G_{I\sqcup J}-\operatorname{diag}(G_I,G_J)\right].
$$
The expansion over complementary even sublists has at most
$4^l$ terms. Each is a signed product of one principal
Pfaffian on the first sublist and one on each part of
the complement, with empty Pfaffian one. Use subadditivity
of the cube root and Hölder with exponents $3,3,3$ in (1).
The union of three matchings is a matching. This gives
$$
 E|\det G_{I,J}|^{1/3}\le C^l e^{-cD(I\sqcup J)/b}.                 \tag{2}
$$
It also holds for $L_b^{-1}=GC$ since right multiplication by
$C$ permutes signed columns within a single site. Distinct
lists can overlap. No separate moment of a product of
unbounded entries was required.

## 2. A test using only the links near one cell

For integer radius $R\ge1$ replace $\operatorname{sign}H$ by
$$
    \frac H7 \sum_{\substack{0\le l\le R\\
                         \mathrm{binomial\ series}}}
       4^{-l}{2l\choose l}(1-H^2/49)^l
$$
in $L_b$, giving $L_b^{(R)}$. By the two bands in target (2)
the norm error is at most $98(97/98)^{R+1}$. The powers
have fine propagation at most $2R+1$ and the actual $Q_b$
uses only its own cell. In particular, for any two cells
$X,Y$, using operator norm on the cell blocks, there is an
absolute $\nu>0$ with
$$
 \|L_b-L_b^{(R)}\|\le C e^{-\nu R},\qquad
              \|(L_b)_{XY}\|\le C e^{-\nu d_b(X,Y)} .
$$
For the second estimate truncate at a fixed small fraction
of the distance, bounding the finitely many short distances
by $\|L_b\|\le2$. Use the descending frames, so all local
input data can be read in the frame of their cell.

Fix small $q>0$ below and put $\zeta=q/1000$.
For each coordinate column $u$ of cell $X$ minimize
$$
 \left\|\mathbf1_{B(X,2R)}
             (L_b^{(R)}v-u)\right\|^2
       +e^{-2(q+\zeta)R}\|v\|^2,
             \qquad \operatorname{supp}v\subset B(X,R).            \tag{3}
$$
Here $B(X,R)$ is the closed cell ball and the norms use
counting. Require this minimum to be at most $e^{-2qR}$
for **every** column of $X$. The test uses links based
within $6R$ of $X$. On success its unique minimizers obey
$$
 \|v\|\le e^{\zeta R},\qquad
 \|\mathbf1_Y(L_b v-u)\|
      \le C e^{-qR/2-q d_b(X,Y)/8}.                                 \tag{4}
$$
On the inner $2R$ ball use (3) and the norm error. Outside,
the block estimate and Cauchy–Schwarz on the input ball
give $C(1+R)^2 e^{\zeta R-\nu(d_b(X,Y)-R)}$.
Choose $q<\nu/100$. Neither side of the test uses the
full inverse.

## 3. Many failures without independence

There are absolute $K,c>0$ such that for any finite list
of cells $X_i$ and radii $R_i\ge K(1+\log b)$ with
$d_b(X_i,X_j)>12(R_i+R_j)$ at distinct positions,
$$
 \boxed{\displaystyle
 \Pr(\text{failure at every }(X_i,R_i))
    \le \exp\!\left[-c\sum_{i\ \mathrm{tests}} R_i\right].}         \tag{5}
$$
This includes the single-test case with no bound on the radius.

On failure choose a coordinate $u_i$ witnessing it. There
is a vector $z_i$ of norm at most one supported in
$B(X_i,2R_i)$ with
$$
 |z_i^\dagger u_i|>e^{-qR_i},\qquad
 \|z_i^\dagger L_b\mathbf1_{B(X_i,R_i)}\|
                       \le C e^{-(q+\zeta)R_i}.
$$
Indeed project $(u_i,0)$ off the range of the stacked map
in (3) and normalize the residual. Its first component is
$z_i$. Orthogonality and the norm error prove the second
bound. With $l$ tests, the matrix of $z_i^\dagger u_j$
is diagonal. Insert $L_b L_b^{-1}$ on the positive body
and expand the determinant linearly in its $l$ rows. If
$y_i$ denotes a chosen slot in row $i$, write
$d_i=d_b(X_i,y_i)$. The coefficient of the minor with
rows $(y_i)$ and columns $(u_i)$ costs at most
$$
  C^l \prod_{i\ \mathrm{tests}}
  \exp[-(q+\zeta)R_i\mathbf1_{\{d_i\le R_i\}}
                          -\nu'(d_i-3R_i)_+] .
                                                                    \tag{6}
$$
Here $x_+=\max(x,0)$. Use $\|L_b\|\le2$ in the middle
range and the block bound from the $2R_i$ ball beyond
$3R_i$, taking e.g. $\nu'=\nu/2$ to absorb its polynomial
size. This envelope is independent of all chosen witnesses.

Take the cube root of the absolute expansion, multiply by
$\exp(q\sum_i R_i/3)$ using the strict diagonal bound and
use (2). For an index with $d_i>R_i$ there are two cases.

* If no other $y_j$ is in $B(X_i,R_i)$, the slot $u_i$
  is matched at distance at least $R_i$ in cell steps.
  Its fine edge length divided by $b$ is at least $R_i-4$.
  Charge at most half the length to either end.
* If some $y_j$ is in that ball, then
  $d_j>11R_i+12R_j$. The selected $j$ cannot be used by
  two different such balls. Half the last exponent in
  (6) after taking the cube root pays at least
  $11\nu' R_i/6$.

Thus for all the outer indices together the matching
and half the tail supply at least
$c_1\sum_{d_i>R_i}R_i$ in the negative exponent, with
$c_1>0$ independent of $q$ once $R_i\ge8$. Take
$q<\min(\nu/100,c_1)$. The inner indices retain
$\zeta R_i/3$ each after applying the diagonal bound.
The sum over $y_i$ with the remaining half-tail costs
$C b^4(1+R_i)^4$ per test. The union over $u_i$ costs
$12b^4$ per test. Increasing $K$ absorbs all these costs
in half of the remaining exponent and proves (5).

For the union of failures of two independent histories
at fixed coarse links, averaged in the original coarse
marginal, (5) holds with smaller $c$. Sum over the
assignments of tests to histories and apply Cauchy–Schwarz
to the two event indicators. Each marginal has law $E$.
There is no requirement of independence across balls.

At fixed finite volume the test succeeds eventually at
each cell on $p>0$, also directly by taking $v=L_b^{-1}u$
once the inner ball contains the torus. The probabilities
in (5) are uniform in that volume. They do not assert
success on the zero-body set for independent fine tags.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
