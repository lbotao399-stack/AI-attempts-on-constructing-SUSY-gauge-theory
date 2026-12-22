# A lower integral for the residual determinant using six rows

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205. Adjoint overlap C14 and C18 at D01 and D02.
Human operator Li Botao. OpenAI Codex GPT-6 /root, 22 December 2026 UTC.
Input main **d3e828cac66f06aca6209143c9f125992290a936**.

Use the test set, the two masses, the classes and all notation of
[the regular inverse (1)–(9)](overlap_common_inverse_dec22.md)
at **2e057f8e709e89239f82185152422663beffb168**. On any nonempty
tested set at one common value of $\xi$, take **any** probability
on the halves. For two independent samples with this same law and
$v=m$ or $0$ we prove
$$
 \boxed{\displaystyle
    K_v e^{-G_v}\le e^{C H_0},\qquad
           \mathbb E[K_v e^{-G_v}]\ge e^{-C H_1\ell}.}              \tag{1}
$$
Here $H_0=A\beta^{-1-\alpha/3}$, $H_1=A\beta^{-1-\kappa}$,
$\ell=1+\log\beta$, $\alpha=1/1000$ and $\kappa=1/100000$.
In particular $H_1\ell=o(A/\beta)$. The first bound was
proved there. The proof of the lower bound must allow both
an inverse in the regular factor and exact zeros in the mixed
physical determinant.

## 1. The extra rows

Work within one class. In the following formulas the ordered pair
$(i,j)$ is either $(X,Y)$ or $(Y,X)$. Set
$$
 \begin{aligned}
 D_{ij}&=(1-T_i T_j)^{-1},&
 A_i&=U_i\widehat R_*^\dagger(1-T_i),\\
 N_i&=A_i[1-C_j D_{ij}(1-T_i)],&
 E_i&=L_j D_{ij}.
 \end{aligned}
$$
For $M$ of regular inverse (5),
$$
 \begin{aligned}
 (1-T_i)(1+K_i'+K_j')(1-T_j)&=1-T_i T_j,\\
 M&=\widehat R_*^\dagger(1-T_j) D_{ij}(1-T_i),\\
 U_i M&=N_i-A_i E_i(1-C_i-L_i).
 \end{aligned}                                                       \tag{2}
$$
Indeed $1-T_j=1-T_i T_j-(1-T_i)T_j$. In $D_{ij}$ one
sample stays fixed and small when the **other** list is
continued on the full polydisc. The product in either
order has norm at most $C\beta^{-0.11+0.05}<1/2$ there.

On six copies of the boundary space use two main slots
$z_X,z_Y$ and two auxiliary slots $u_i,v_i$ for each $i$.
Write $z=z_X+z_Y$ and $b=\beta^{3\kappa}$. Define the operator
$1+\mathcal A$ by the following output rows, in the slots on the left:
$$
 \begin{array}{rcl}
       z_i&\longmapsto& z_i+N_i z+b^2 A_i u_i,\\
       u_i&\longmapsto& u_i+b^{-2} E_i(1-C_i)z+b^{-1}E_i v_i,\\
       v_i&\longmapsto& v_i+b^{-1} L_i z.
 \end{array}                                                         \tag{3}
$$
All additions have finite rank at the samples. Eliminate first
$v_i$ and then $u_i$ in the determinant. The auxiliary diagonal
blocks are identities and the resulting main addition in slot $i$
is $U_i M z$. Cycle the map summing the two inputs. Thus
$$
 \begin{aligned}
 \det(1+\mathcal A)&=\det[1+(U_X+U_Y)M],&
 \operatorname{Tr}\mathcal A&=\operatorname{Tr}(N_X+N_Y),\\
 \left|\operatorname{Tr}\mathcal A-
                \operatorname{Tr}[(U_X+U_Y)M]\right|
           &\le C\sqrt{H_0 H}\le C H_1 .                            \tag{4}
 \end{aligned}
$$
The last bound applies only at real samples and follows from
$\|A_i\|_{\rm HS}\le C\sqrt{H_0}$, $\|E_i\|_{\rm HS}\le C\sqrt H$
by regular inverse (4)–(6) and (2).
Write
$$
                   F_1(X,Y)=e^{-\operatorname{Tr}\mathcal A}
                                              \det(1+\mathcal A).
$$
Then (4) and regular inverse (7) give
$|F_1(X,X)|\ge e^{-C H_1}$ and
$K_v e^{-G_v}\ge e^{-C H_1}|F_1(X,Y)|^{1/2}$. No inverse near a
zero of the latter determinant is used.

## 2. The two row groups

Place $z_i,v_i,u_j$ in group $i$, on both rows and columns.
Keep sample $i$ fixed, and replace sample $j$ by arbitrary
values on the polydisc of regular inverse (8)–(9) only in the
**rows** of group $i$. The squared Hilbert–Schmidt bounds,
before a frequency weight, are as follows:
$$
 \begin{array}{c|c}
 \text{row addition}&\text{squared bound up to a fixed constant}\\ \hline
 z_i & H_0(\beta^{2\kappa}+b^4)\\
 v_i & H b^{-2}\\
 u_j & H(b^{-4}\beta^{2\kappa}+b^{-2}) .
 \end{array}                                                         \tag{5}
$$
For the first row $A_i$ has its real sample bound and $C_j$
costs $C\beta^\kappa$, with $\|D_{ij}\|\le2$. For the last row
$E_j=L_i D_{ji}$ starts with the **fixed** sample, and in
$1-C_j$ no $L_j$ occurs. This is the role of $v_j$ in (3).
All bounds in (5) are at most $C H_1$ since
$\alpha/3>13\kappa$ and $H=A\ell^2/\beta$.
Leaving a factor $1-T_j$ in the last row could instead cost
$\beta^{0.05}$ in norm.

With the frequency weight $\Lambda$ of the coordinate proof on
each output, all these row additions have trace norm at most
$C A\beta^4$. Indeed they start with $U_i$ or $L_i$, and every
remaining factor uses (4),(6),(9) of regular inverse and the
inverse bound above. Therefore, with
$$
             \Lambda'=2(1+\beta^{-6}\Lambda^{1/2}),\qquad
                         p=\lceil C_4\ell\rceil ,
$$
their squared Hilbert–Schmidt norms after $\Lambda'$ are at most
$C H_1$. For a row addition $B$ use
$\|\Lambda^{1/2}B\|_{\rm HS}^2\le\|B\|\|\Lambda B\|_1$,
where $\|B\|\le C\beta^2$ by the product formulas and the bounded
sample norms of $U_i,L_i$. Also
$$
    \operatorname{Tr}(\Lambda')^{-p}
                  \le C A\,2^{-p}\beta^{96}\le C H_1 .
$$
Indeed rescale absolute frequency by $\beta^{96}$ and integrate
$(1+x^{1/16})^{-32}$, increasing $C_4$ sufficiently.
Use the same $p$ in regular inverse (8).

## 3. Complementary determinants with the trace removed

We spell out why the [squared minors estimate](overlap_terminal_minors_dec20.md)
with [linear trace removal §1](overlap_sewing_trace_dec20.md)
works for these two different row groups. First compress (3)
to finite symmetric frequency sets on all six slots. In row
group $i$ write its addition as $(B_{ii},B_{ij})$ in own and
other columns. Take all maximal minors of
$$
 \left(1+\Lambda' B_{ii}(\Lambda')^{-1},\
                       2\Lambda' B_{ij}\right)
$$
multiplied by $\exp(-\operatorname{Tr} B_{ii})$. For its
rectangular addition $B'$ to $(1,0)$, (5) with the weight gives
$\|B'\|_{\rm HS}^2\le C H_1$. By Cauchy–Binet, the squared
norm of the unscaled-by-exponential list is the Gram determinant.
The sum of the Gram eigenvalues minus dimension is
$2\operatorname{Re}\operatorname{Tr} B_{ii}+\|B'\|_{\rm HS}^2$.
Thus the squared norm **after** the exponential is at most
$e^{C H_1}$ on the whole other polydisc, by $x\le e^{x-1}$.
Use the column permutation signs for the second list in the
complementary expansion.

Each row group may use a different holomorphic function of
the other variables. In particular there is no assertion that
(3) is bounded for **both** lists complex at once. Expand
each list on its own other polydisc. Parseval on finite tori
and exhaustion of the variables give sum of squared Taylor
coefficients at most $e^{C H_1}$ for each fixed sample.
Finite restrictions converge at the actual lists by regular
inverse §4 and (2). If a minor omits the subset $S$ in its
own columns and takes $T$ in the others with $|S|=|T|=k$,
its weight multiplier is $2^k\prod_{v\in S}\lambda_v$,
where $\lambda_v$ is the corresponding entry of $\Lambda'$.
Its complement has the other multiplier $2^k\prod_{v\in T}\lambda_v$.
As in squared minors §2 the two coefficient lists, tensoring
also each sample's own weighted monomials, thus give a bilinear
factorization of the compressed $F_1$ with diagonal entries
$$
        4^{-k}\prod_{v\in S}\lambda_v^{-1}
             \prod_{v\in T}\lambda_v^{-1}\mu^{-\gamma-\delta}.
$$
Here $\gamma,\delta$ index Taylor powers and $\mu$ denotes
the weights in (8) of regular inverse. The squared sum of
the monomials on each actual list is
$\prod_i(1-|\mu_i t_i|^2)^{-1}\le e^{C H_1}$ by (8).
Hence both outside vectors have norm at most $e^{C H_1}$.

The sum of $p$th powers of the diagonal is at most $e^{C H_1}$
by the frequency count and (8), allowing both subsets separately.
On any $n$ samples the matrix of compressed $F_1$ divided by
$n$ therefore has a rank $e^{C(1+p)H_1}$ approximation with
trace norm error below $e^{-C_5 H_1}/4$, for any required fixed
$C_5$. Discard weights below $e^{-C_6 H_1}$, using the product
of the two outside Hilbert–Schmidt bounds after normalization
by $\sqrt n$. Pass to increasing frequency sets at this fixed
sample list. The real additions converge in trace norm by
their finite rank. The determinant and trace converge, and
the tail sum of singular values satisfies the same bound.
Take $C_5$ large enough for the diagonal lower bound of §1.
The trace norm of the sample matrix is at least $e^{-C_5 H_1}$
by removing diagonal phases. Cauchy–Schwarz on the retained
singular values gives
$$
       n^{-2}\sum_{i,j\ {\rm sample\ labels}} |F_1(X_i,X_j)|^2
                                          \ge e^{-C(1+p)H_1}.
$$
Draw independently and send $n$ to infinity, using
$|F_1|\le e^{C H_1}$ from the same vectors. This proves
$\mathbb E |F_1|^{1/2}\ge e^{-C(1+p)H_1}$ on a class.
Keep just within-class pairs for the nonnegative integral
in (1). Their probability is the sum of the squared class
probabilities and hence at least $e^{-C H_0}$. This proves
(1), including arbitrary joint null and nonsingular sectors
in the sample support.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
