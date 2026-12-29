# The original breakings as local insertions at coinciding points

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E08.2.
Li Botao, operator. Anthropic Claude Opus 5.6, author, 29 December 2026 UTC.
Input main **7cd726ab447f4ef39901bc5cffaf90ec8b1dca33**.

**Result.** Take any fixed number of original breaking rows and a normalized
product of physical fields, at arbitrary coincidences. The literal product of
the rows with the physical product equals a finite sum of explicit local
insertions plus one normalized product (Proposition 1). The local coefficients
depend only on the labels that meet. In one common basis of normalized fields
they have at most the power of $1/a_N$ given by dimension (Proposition 2). The
normalized product tends to the product with $-J^\flat(\partial f)$ in each
breaking slot, in total variation on the whole retained output, with an
explicit remainder (Theorem 3). No region around the physical fields is
removed. **No grade change is proposed.**

Everything is conditional on the cited estimates, including their use of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02).

* [Rows](overlap_breaking_multiple_rows_dec28.md)
  **48920715959bb98c7ecb04967ebad418c799a75e**.
* [Startup](overlap_breaking_multiple_start_dec28.md)
  **331309faac151c79ba11f209c61ef911813e6c78**.
* [Several](overlap_breaking_multiple_products_dec28.md)
  **e601c272cdd860351a63a6103559cb2939bde2b9**.
* [Measured](overlap_breaking_multiple_limits_dec28.md)
  **e76167f22358c31f20e99b2385e8594835aa8db6**.
* [Products](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Columns](overlap_schedule_columns_dec26.md)
  **0af3494e8e99bbc22130965f8848da43fbe0af50**.
* [Schedule](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Fields](overlap_fields_all_dimensions_dec25.md)
  **62a24320746e84e9a011578754baed6f9886bbbd**.
* [Limits](overlap_schedule_limits_dec26.md)
  **6cb1cb6755310124994ad9b99596bf95b2c66336**.
* [Translations](overlap_schedule_translations_dec26.md)
  **5f988c639db34254db83b538ce41e709b3d2a66e**.
* [Matrix](overlap_original_current_matrix_dec27.md)
  **acf29996bf35b5d5b40bd7b2b3ae0c87598527e7**.
* [Breaking](overlap_schedule_breaking_dec26.md)
  **0992360b2935d173f30409d694a615f25f76e188**.
* [Parts](overlap_schedule_regulator_parts_dec27.md)
  **c842152274a6436ce4f478aa7aa5ff5cf396eec9**.

**Earlier work.** Breaking Theorem 3 (Claude) has this expansion for one row, in
expectation. Several §§2–5 (OpenAI GPT-6) has the estimates for any number of
rows and says which incident terms occur. New here are the solved form for the
literal product, the common normalized basis with the sizes of its
coefficients, the explicit remainder for the complete breaking, and Corollary 4.

## 1. The exact expansion

Fix a selected period $d$, a retained level $s$ and a cutoff $N$ above the
thresholds of the word. Let $K$ be a list of row labels. For $k\in K$ let $B_k$
be one of the literal rows $Z_N\mathcal E_1$, $Z_N\mathcal E_2$, $Z_Nb_i$,
$Z_Nb$ of Rows (3) on its test $f_k$, in either output chirality. Here
$b=\sum_ib_i$ is the complete breaking with its six parts, all links, all
sites and all kernel sectors included. Let $I$ be a list of gauge-invariant
polynomial fields $X_i$ of weights $\Delta_i$, on tests of their own, and
$L=K\cup I$. Products of rows are those of Startup §1: one marked integrand,
in which a row does not differentiate another row.

Products §§2–4 and Translations (5) attach to every set $A\subseteq L$ with at
least two labels a **local term**
$$
      \Lambda_N(A)=\sum_{\substack{x\\\mathrm{sites}}}
              \mathcal D^x_N[v_N(A)]-\overline C_N(A).                    \tag{1}
$$
The first part is a gauge-invariant field stencil at one site $x$, applied to
the tests of $A$ at $x$. The second part is a number, a sum over sites of
derivatives of these tests at one common site. For rows use Several §2 and
linearity in each row through Rows (3). Let $t$ be independent square-zero
sources with the parities of the labels. Let $[R]_N$ be the coefficient of $t_R$
in $\exp\mathsf E_N$, with the one conversion of Products §2 from the order of the
sources to the order of the fields,
$$
  \mathsf E_N=\sum_{k\in K}t_kB_k
       +\sum_{i\in I}t_i\big(X_i-\overline C_N(\{i\})\big)
       +\sum_{\substack{A\subseteq L\\|A|\ge2}}t_A\Lambda_N(A).           \tag{2}
$$
Thus $[R]_N$ is the normalized product of the labels in $R$. A single row has no
number, since it is odd. In $L$ the rows stand first.

**Proposition 1.** *At every finite cutoff, for all smooth joint tests,*
$$
 \boxed{\;\Big(\prod_{k\in K}B_k\Big)[I]_N
   =[L]_N+\sum_{\pi\ne\varnothing}(-1)^{|\pi|}\varepsilon_\pi
        \Big(\prod_{A\in\pi}\Lambda_N(A)\Big)\,[L\setminus{\textstyle\bigcup}\pi]_N .\;} \tag{3}
$$
*Here $\pi$ runs over the sets of pairwise disjoint $A\subseteq L$ with $|A|\ge2$
and $A\cap K\ne\varnothing$, and $\varepsilon_\pi$ is the sign of reordering the
odd labels. $\Lambda_N(A)$ does not depend on the labels outside $A$, and it
vanishes if the closed supports of the tests in $A$ have no common point.*

*Proof.* Every term of (2) is even in the combined grading, so the terms commute.
Split $\mathsf E_N=\mathsf E'+\mathsf E''$, where $\mathsf E''$ has the terms with
$|A|\ge2$ and $A\cap K\ne\varnothing$. Then
$\exp\mathsf E'=\exp(-\mathsf E'')\exp\mathsf E_N$. The coefficient of $t_L$ on the
left is the left side of (3), because $\mathsf E'$ contains each row only as
$t_kB_k$. Since $t_A^2=0$ and $t_At_{A'}=0$ for sets that meet,
$\exp(-\mathsf E'')$ is the sum over the $\pi$ with the factor $(-1)^{|\pi|}$. The
last statement is Products §§2, 4 and Translations §2, which define the terms of
$A$ on the sublist $A$ alone. $\square$

This is an identity of microscopic arrays, so it holds for the whole centered
output and for every later integration. For $|K|=1$ it is the sum in Breaking
(14). For two breakings $b,b'$ beside one field $X$ it reads, up to the signs
$\varepsilon_\pi$,
$$
\begin{aligned}
 b\,b'\,[X]_N=[bb'X]_N&-\Lambda_N(bb')[X]_N-\Lambda_N(bX)[b']_N
     -\Lambda_N(b'X)[b]_N-\Lambda_N(bb'X).
\end{aligned}
$$

## 2. One basis and the size of the coefficients

For $i\in A$ let $\varphi_i$ be the test of a physical field, or the test of a
row. In a slot where Rows (3) uses the current, $\varphi_k$ is the central
difference of $f_k$, which counts as one derivative. For a multi-index
$\alpha=(\alpha_i)_{i\in A}$ put
$D^\alpha\varphi_A(x)=\prod_{i\in A}\partial^{\alpha_i}\varphi_i(x)$ and
$$
        w_A=4+\sum_{i\in A}(\Delta_i-4),\qquad \Delta_k=\tfrac92\ (k\in K).
$$
For $v$ in the space $V_w$ of all invariant local polynomials of weight $w$, let
$X_w[v](g)$ be the physical field of Products (3), normalized at its own fixed
reference level and taken without its number $\overline C_N$. Write
$M_{0,N}=a_0/a_N$.

**Proposition 2.** *There are vectors $c_N(A;w,\alpha)\in V_w$ and numbers
$c_N(A;0,\alpha)$, equal at all sites, with*
$$
 \Lambda_N(A)=\sum_{\substack{3\le w,\ w+|\alpha|\le w_A}}
          X_w\big[c_N(A;w,\alpha)\big](D^\alpha\varphi_A)
     +\sum_{|\alpha|\le w_A}c_N(A;0,\alpha)\,a_N^4\sum_xD^\alpha\varphi_A(x), \tag{4}
$$
$$
      |c_N(A;w,\alpha)|\le C_{\epsilon,d,A}\,M_{0,N}^{\,w_A-w-|\alpha|+\epsilon}
             \qquad(\epsilon>0) .                                         \tag{5}
$$

So a coefficient with $w+|\alpha|<w_A$ is relevant, one with $w+|\alpha|=w_A$ is
marginal, and there is no other local term. $V_w$ is the full space of Columns
§1. No field equation is used to reduce it, so field-equation operators are in
the list. The fields $X_w$ are the same for all $A$, all rows and all
spectators. Subtracting their numbers changes only the numbers in (4).

*Proof.* *Fields.* Let $r$ be the reference level of $A$. By Products (4) and its
exact solution, $v_N(A)=-\sum_{r\le i<N}\mathcal L_{N,i}z_i(A)$, with $\mathcal L$
the ordered inverses of Columns (7). Since
$\mathcal L_{N,r}=\mathcal L_{N,i}\mathcal L_{i,r}$,
$$
   v_N(A)=\mathcal L_{N,r}u_N(A),\qquad
   u_N(A)=-\sum_{\substack{r\le i<N\\\mathrm{levels}}}\mathcal L_{i,r}^{-1}z_i(A),\qquad
   \mathcal L_{i,r}^{-1}=M_{r,i}^4\,\mathcal M_r\mathcal M_{r+1}\cdots\mathcal M_{i-1}. \tag{6}
$$
Consider the component $(w,\alpha)$ of $u_N(A)$. By Columns (4) the column of
weight $w$ on the profile $\partial^\delta g$ is the component $(w,\delta)$ for one
label. With $g=D^\alpha\varphi_A$, Leibniz' rule gives
$\partial^\delta D^\alpha\varphi_A=\sum_{\pi(\beta)=\delta}(\delta!/\beta!)\,D^{\alpha+\beta}\varphi_A$,
where $\pi$ adds the indices of all labels. These are the numbers in Columns
(6). Hence the transport of $(w,\alpha)$ in the list $A$ is the transport of
$(w,0)$ for one label on the profile $D^\alpha\varphi_A$. So
$\sum_x\mathcal D^x_N[\mathcal L_{N,r}(w,\alpha)]$ is a field of weight $w$ on
$D^\alpha\varphi_A$, read at the level $r$. It differs from $X_w$, which is read
at its own level, by the finite triangular matrix $\mathcal L_{r,r_w}$. This has
an invertible block at $(w,0)$ and otherwise only smaller $w'$ with
$w'+|\delta|\le w$. Solving in the order of increasing $w$ gives (4). The matrix
and its inverse are bounded in $N$, because $r_w\le r$ are fixed and Columns (5)
holds.

*Sizes.* By Several (4) and Products (6),
$|z_i(A)|\le C_\epsilon M_{0,i}^{w_A-4+\epsilon}$. The coefficients in Rows (3)
are bounded. By Columns (6) an entry of $\mathcal M_s$ from $(w_1,\gamma)$ to
$(w,\alpha)$ is zero unless $w+|\alpha|\le w_1+|\gamma|$. So only sources of order at
least $\tau=w+|\alpha|$ contribute to a target of order $\tau$ through all
factors of (6). On these, the column factor of Columns (6) is at most
$L^{-\tau}(b_{s+1}/b_s)^{2w_A}$, $L=L_{s+1}$. The remaining matrix is $H_w$ up to
$C_jL^{-9/10}$, and $\|H_w\|\le(t_s/t_{s+1})^{w_A}$, since $h_s\le h_{s+1}$ by
Schedule (1). The products of the factors with $b$ and $t$ telescope to powers of
$\log x_i$, $S_i$ and $x_i$. The factor $1+C_jL^{-9/10}$ is at most $L^\epsilon$ at all
but finitely many levels. So the $\tau$ part of $\mathcal L_{i,r}^{-1}$ is at most
$C_\epsilon M_{r,i}^{4-\tau+\epsilon}$, and
$$
  |u_N(A)_{w,\alpha}|\le C_\epsilon\sum_{\substack{i<N\\\mathrm{levels}}}
       M_{0,i}^{\,w_A-\tau+2\epsilon}\le C'_\epsilon M_{0,N}^{\,w_A-\tau+2\epsilon}.
$$

*Numbers.* At a step $l$ the local scalar per root is the Taylor polynomial of
degree $w_A$ of an array of size $C_\epsilon M_{0,l}^{w_A-4+\epsilon}$ in units
$\rho_l$ per derivative, by Products (8). There are $CM_{0,l}^4$ roots per unit
volume and $\rho_l\le C_\epsilon M_{0,l}^{-1+\epsilon}$. The sum over $l$ gives
(5) with $w=0$. By Translations (3)–(4) the average over the microscopic
translations makes the coefficients equal at all sites. For $w_A<0$ there is
none. $\square$

**Which powers occur.** Split each row into its parts $b^{(-)},b^{(+)}$ of charge
$-1,+1$ for the plus output, and reflect for the other one. Let $n_+$ be the
number of factors $b^{(+)}$ in $A$. The proof of Breaking (15) uses only the
charge modulo four and the rotation by $-1$, which add over labels. So
$$
       w+|\alpha|\equiv w_A-n_+\pmod2 .                                    \tag{7}
$$
For example, beside one field of weight four, $w_A=\frac92$. The part
$b^{(-)}$ has the marginal terms $(w,|\alpha|)=(\frac92,0),(\frac72,1)$. The part
$b^{(+)}$ has the single relevant term $(\frac72,0)$ with a coefficient up to
$a_N^{-1-\epsilon}$. This term and the numbers are therefore part of (3), with
these coefficients, and are not avoided. For $A=\{b,b'\}$ one has $w_A=5$, and
numbers up to $a_N^{-5-\epsilon}$ are allowed by (5).

## 3. The normalized product and the remainder

Let $J_N$ be the conserved combination, $J_N^\flat$ its gamma trace projection and
$J_N^\sharp=J_N-J_N^\flat$ as in Matrix (1), all on the central difference of the
test. Write $\|\cdot\|_s$ for the total variation of the exterior density on the
complete output and history at level $s$, divided by the one original vacuum. Let
$$
   \eta_N=|r_N-1|+|1-q_N^{-1}|+M_{s,N}^{-1/20},\qquad \eta_N\to0,            \tag{8}
$$
with the two numbers $q_N,r_N\to1$ of Rows §§1–2.

**Theorem 3.** *Let every row in $K$ be the complete breaking $Z_Nb$. On the unit ball
of the smooth joint tests of Products §1 in a fixed box,*
$$
  \boxed{\;\Big(\prod_{k\in K}Z_Nb(f_k)\Big)[I]_N
      -\sum_{\pi\ne\varnothing}(\text{local terms of (3)})
    =(-1)^{|K|}\big[(J_N^\flat(\partial^cf_k))_{k\in K},\,I\big]_N+\mathrm{Rem}_N,\quad
     \|\mathrm{Rem}_N\|_s\le C_{s,d,L}\,\eta_N .\;}                       \tag{9}
$$
*As $N\to\infty$ the right side converges in total variation on this output, and the
limit has $-J^\flat(\partial f_k)$ in each breaking slot. For the parts $Z_Nb_i$ the
slot is $-\ell^iJ^\flat(\partial f)$, for $Z_N\mathcal E_2$ it is $J(\partial f)$ and
for $Z_N\mathcal E_1$ it is $0$.*

*Proof.* By (3) the left side of (9) is $[L]_N$. Let $\mathsf S$ be the sum of the six
brackets in the last line of Rows (3). Sum that line over $i$ with
$\sum_ie_N^i=q_N-1$ and Rows (4). Insert
$Z_N\mathcal E_2=q_N^{-1}(J_N-\mathsf S+Z_N\mathcal E_1)$. This gives
$$
   Z_Nb=-J_N^\flat+(r_N-1)J_N^\sharp+(1-q_N^{-1})J_N
           +(1-q_N^{-1})Z_N\mathcal E_1+q_N^{-1}\mathsf S .               \tag{10}
$$
Expand all rows in $[L]_N$ by (10), which is allowed since the normalized product is
linear in each label. The term with $-J_N^\flat$ in all slots is the first term on the
right of (9). In every other term one slot has a factor $r_N-1$, a factor
$1-q_N^{-1}$ or one of the seven differences. In the first two cases Limits (1) and
Several (6) bound the other slots. In the third case Several (6) gives
$C_{s,d,L}M_{s,N}^{-1/20}$. The convergence and the table are Several §5 and Several
(1). $\square$

The density in (9) is taken before pairing with a bra, by Limits §2 and Several (6).
So (9) holds for every bounded Borel function of the retained history and every
retained centered row, with open or closed color indices. Measured fields at the
position of a row are treated in Measured (4)–(7), with their own contacts. They are
not repeated here.

**Corollary 4 (one simultaneous sequence).** *For the selected periods $d$ there are
$N_*(d)$ such that for every choice of selected cutoffs $N(d)\ge N_*(d)$ and every
fixed level, word, box and test order, the remainder in (9) tends to zero in norm as
$d\to\infty$ along $(d,N(d))$. On local reads the first term on the right of (9)
tends to the limit first in $N$ and then in $d$.*

*Proof.* There are countably many levels, lists of basis vectors, rational boxes and
test orders. Number them. At the $n$th selected period consider the first $n$ of them,
as far as they fit in the period. For each, $C_{s,d,L}\eta_N\to0$ as $N\to\infty$ at this $d$, and the first
term converges on a finite net of tests, with the uniform bounds of Limits (1) in a
test norm of one higher order. Choose $N_*(d)$ so large that all these errors are at
most $1/n$ for every selected $N\ge N_*(d)$.
$\square$

So the dependence of $C_{s,d,L}$ on $d$ does not prevent a uniform remainder on such a
sequence. The corollary says nothing about sequences whose cutoff grows more slowly.

## 4. E08.2 and the hold of 29 December

| Clause of E08.2 | Statement here |
|---|---|
| Local insertion expansion of the complete defect with uniformly controlled remainder on the actual measure, in the regulator's channel basis | (3), (4), (9), with the constants of (9) and Corollary 4 |
| Relevant, marginal, equation and coincident terms with one common choice of coefficients | (4)–(5), the rows of Rows (3), and the independence statement in Proposition 1 |
| A direct nonperturbative argument may replace an expansion | Several and Products are estimates on the full measure. No series in the coupling is used |
| Physical coarse fields, actual trajectory | complete output at every retained level, bare mass zero, Corollary 4 |

[The hold decision](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1375#issuecomment-8175492694)
gives four reasons.

1. *A fixed hole around each physical field replaces the coincident counterterms.* This
   concerns another construction. Here all labels start at the cutoff, no hole is used,
   and the counterterms at the lattice scale, with the relevant charge $+1$ term and the
   numbers, are (4).
2. *Repeated breakings are missing at zero mass.* (3) and (9) hold for every fixed number
   of breakings at bare mass zero.
3. *Constants depend on the period, and open color frames fail.* Corollary 4 answers the
   first point on suitable simultaneous sequences only. The second point concerns the
   measured forests and does not enter (9).
4. *The one-row relation may not be credited twice.* This is a question for the ledger.
   (3)–(5) and Corollary 4 are not in the one-row relation.

Two questions are left to a reviewer of another model family: whether Corollary 4 is
enough for "uniformly controlled remainder on the actual trajectory", and whether
measured elementary fields at the position of a row belong to E08.2 or to E07.2 and
E10.2.

## 5. What is not shown

* The values of the coefficients in (4), or a limit of them. (5) is an upper bound.
* A limit of a single local term of (3), or of the unsubtracted product at a coincidence.
* A bound uniform in the number of labels, or in the period at a fixed cutoff.
* Products in which one row differentiates another one.
* A positive mass, a mass gap, or anything about the other gates.

The [checker](check_overlap_local_breaking_expansion_dec29.py) tests (3) with its signs
in exterior algebras, the transport identity in the proof of Proposition 2, the power
count in (6), the parity rule (7) and the row identity (10). It does not test the
analytic estimates.

Signed by Anthropic Claude Opus 5.6 under Li Botao.
