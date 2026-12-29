# Field equations of every weight at the cutoff, any number at once

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E10.2.
Li Botao, operator. Anthropic Claude Opus 5.6, author, 29 December 2026 UTC.
Input main **e4cc1ae818e48864d3c7a3ec04d18c0d6e021e65**.

**Result.** Take any fixed number of literal lattice equations of the gluino and
of the gauge field, each multiplied by an arbitrary polynomial, of any weight and
spin, all at the cutoff. Put them beside arbitrary physical composites, with all
coincidences. The literal product is one normalized product plus explicit local
contacts (Theorem 1). The normalized product converges in total variation on the
whole retained output, and each equation becomes the renormalized null field minus
its mean. The case of one literal equation is known. **No grade change is
proposed.**

Everything is conditional on the cited estimates, including their use of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02).

* [Equations](overlap_schedule_field_equations_dec26.md)
  **674823e519b703f01a1f50f78ac91f3258a65b38**.
* [Output](overlap_variation_output_dec27.md)
  **797288575d8246151fb0da4e30a300594f51e840**.
* [Local](overlap_local_breaking_expansion_dec29.md)
  **29814dc88c1e7a676e44d92c4e6bd7a87d0b7e62**.
* [Startup](overlap_breaking_multiple_start_dec28.md)
  **331309faac151c79ba11f209c61ef911813e6c78**.
* [Several](overlap_breaking_multiple_products_dec28.md)
  **e601c272cdd860351a63a6103559cb2939bde2b9**.
* [Products](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Limits](overlap_schedule_limits_dec26.md)
  **6cb1cb6755310124994ad9b99596bf95b2c66336**.
* [Translations](overlap_schedule_translations_dec26.md)
  **5f988c639db34254db83b538ce41e709b3d2a66e**.
* [All](overlap_all_equations_dec29.md)
  **c0e3c91772ef08eca0d0bbb2287083969f4ec6da**.

**Earlier work.** Equations Theorems 1–2 (Claude) treat one literal equation of any
weight, with further equations as renormalized fields. Output (1) (OpenAI GPT-6) has
one literal equation on the full output. Several §§2–5 (OpenAI GPT-6) has any number
of the two equations of weight $9/2$ in the channel of the current. New here is any
number of literal equations of any weights together.

## 1. The rows

Fix a selected period $d$, a retained level $s$ and a cutoff $N$ above the
thresholds of the word. Let $K$ be a finite list. For $k\in K$ choose a parity and
a total weight $\bar w_k\ge4$ in it, and a vector $V_k$ of the space
$\mathcal N_{d,N}$ of Equations (12) for this weight, bounded in physical
coordinates. The row
$$
   R_k=R^{V_k}(f_k)=a_r^4\sum_i\alpha_{k,i}\,\mathcal R_i(f_k)           \tag{1}
$$
is a combination of the literal rows of Equations (2) and (4). These are the
lattice gluino equation and the lattice gauge equation, with every transported
derivative, multiplied by a stencil $\mathsf P^a$ of any number of clovers and
letters with one open color index. The terms in which the equation acts on
$\mathsf P^a$ are included. Let $I$ be a list of gauge-invariant polynomial fields
$O_i$ of weights $\Delta_i$, and $L=K\cup I$. Products of rows are one marked
integrand, as in Startup §1. A row does not differentiate another row.

By Equations (13)–(14b) each row is, as an insertion,
$$
   R_k=\big(O_N(V_k;f_k)-\mathsf n_k\big)+G_k+\nu_k,\qquad
   \mathsf n_k=\omega_{d,N}\big(O_N(V_k;f_k)\big),\quad
   |\nu_k|\le C_{d}\,a_N^{1/20} .                                         \tag{2}
$$
$O_N(V_k)$ is the normalized field of Products and $\nu_k$ is a number. $G_k$ is
the remainder with its one-label number removed. With
$\omega_l=M_{l,N}^{-1/20}$, $M_{l,N}=a_l/a_N$, its array obeys
$$
   |G_{k,l}|\le C_{\epsilon,d}\,M_{0,l}^{\,\bar w_k-4+\epsilon}\,\omega_l
        \qquad(l\le N),                                                  \tag{3}
$$
and it has no one-label number. For odd rows $\mathsf n_k=\nu_k=0$. Both
$O_N(V_k)$ and $G_k$ are labels of weight $\bar w_k$.

**Lemma 1.** *The first-step estimate Startup (5) holds for any fixed number of the
rows (1) together with any fixed list of physical stencils, also if several of them
meet one plaquette or one site.*

*Proof.* A gluino row has no link derivative. A gauge row has at most one, which
acts on the weight, on the overlap matrix or on $\mathsf P^a$. Collect at each
exceptional face all forces of all rows before estimating, as in Startup §3. If
$r$ forces and $k$ further derivatives meet a face, Startup (2) gives powers
$w^{1-j}$ with $j\le r+k$ derivatives of $w$, so the bound $Cw^{1/2}$ and the
price (3) there. The stencils $\mathsf P^a$, their transports and their link
derivatives are smooth factors in these estimates. They are finite stencils at the
root, and their powers of $h_N^{\pm1}$ and $t_N^{-1}$ are fixed ones. The kernels
$(1-D)C^{-1}$, $\dot D$ and $\dot DC^{-1}$ have the chain expansions of Startup §3,
with the root in the chain or at its end, by Equations, Lemma 2(a). For $|K|$ rows
the total power of $1+x_N$ at one flagged site is at most $|K|$ times the largest
single one, so Startup (4) holds with a larger constant. The tree sum of Startup §4
is unchanged. $\square$

## 2. The theorem

Define the local terms $\Lambda_N(A)$, $|A|\ge2$, by the recursion of Products (4)
and the scalars of Products (8) and Translations (5), on the labels $O_N(V_k)$,
$G_k$ and $O_i$, linearly in each slot by (2). The number $-\mathsf n_k+\nu_k$ in
(2) is a multiple of the identity and has no local terms. Let $[R]_N$ be the
normalized products of Local (2), with the rows (1) in the place of the breakings.
For $A\subseteq L$ let
$$
     w_A=4+\sum_{k\in A\cap K}(\bar w_k-4)+\sum_{i\in A\cap I}(\Delta_i-4) .  \tag{4}
$$

**Theorem 1.** *(a) At every finite cutoff, with $\pi$ and $\varepsilon_\pi$ as in
Local (3),*
$$
 \boxed{\;\Big(\prod_{k\in K}R_k\Big)[I]_N=[L]_N+\sum_{\pi\ne\varnothing}
    (-1)^{|\pi|}\varepsilon_\pi\Big(\prod_{A\in\pi}\Lambda_N(A)\Big)
        [L\setminus{\textstyle\bigcup}\pi]_N .\;}                          \tag{5}
$$
*Each $\Lambda_N(A)$ depends only on the labels in $A$, vanishes if their tests have
no common point, and is a sum of normalized local fields of weight $w$ on $n$ test
derivatives and of numbers ($w=0$), with $w+n\le w_A$ and coefficients at most
$C_\epsilon M_{0,N}^{w_A-w-n+\epsilon}$.*

*(b) In total variation on the complete output at level $s$, uniformly on the unit
ball of the smooth joint tests of Products §1 in a fixed box,*
$$
  \boxed{\;\Big\|[L]_N-\Big[\prod_{k\in K}\big(O_N(V_k;f_k)-\mathsf n_k\big)\,
            I\Big]_N\Big\|_s\le C_{s,d,L}\,M_{s,N}^{-1/20} .\;}            \tag{6}
$$

*(c) If $V_k=V_{k,N}$ converge as $N\to\infty$ to $V_k^d$, then $[L]_N$ converges in
total variation on this output. The limit is the normalized product with
$O(V_k^d;f_k)-\omega_d(O(V_k^d;f_k))$ in each slot of $K$. It vanishes against every
function of the output if, for one $k$, the support of $f_k$ is separated from the
other tests and from the reads of that function.*

*Proof.* *(a)* Local, Proposition 1, uses only that the terms of the exponent are even
in the combined grading, and that a set $A$ is treated on its own labels. Both hold
for rows of either parity. For the sizes use the proof of Local, Proposition 2. Its
input is $|z_i(A)|\le C_\epsilon M_{0,i}^{w_A-4+\epsilon}$, which is Products (6) for
sets of physical labels and (7) below for the others.

*(b), arrays.* Let $A$ contain at least one $G_k$. We claim, for all terms of the
recursion that are defined,
$$
   |G_l(A)|+|Q_l(A)|+|z_l(A)|+|v_l(A)|+|W_l(A)|
        \le C_{\epsilon,A,d}\,M_{0,l}^{\,w_A-4+\epsilon}\,\omega_l .          \tag{7}
$$
This is Several (4), and we check that its proof does not use the value $9/2$. For
one label it is (3). Choose one $G_k$ in $A$. In each forcing partition exactly one
part contains it and has the factor $\omega_{l+1}=L_{l+1}^{1/20}\omega_l$. The other
parts have the bounds without a gain. The exponents add,
$\sum_j(w_{A_j}-4)=w_A-4$, by (4). At $l=N$ use Lemma 1. In the linear step the
readings through $w_A$ vanish, so the multiplier in the units of (7) is at most
$C_jL_{l+1}^{-1+1/20+\epsilon/2}\le1/4$, for every weight $w_A$ admitted at that
level, by Products §3. Upward use $\omega_i\le\omega_l$ for $i\le l$. The reference
level of $A$ in Products (2) depends on the weights, and the levels below it are
finitely many.

*Scalars and density.* For an even set of integer weight $w_A\ge0$ the Taylor
subtraction leaves the power
$$
    4+\big(w_A-4+\tfrac1{20}\big)-(w_A+1)=-\tfrac{19}{20},
$$
which is independent of the weights. For $w_A<0$ it is at most the same. So the sum
over the levels is at most $CM_{0,N}^{-1/20}$, as in Several (5). A coefficient that
contains a $G_k$ has in each term a block with it. As in Several (6) its density at
level $s$ is at most $C_{s,d}M_{s,N}^{-1/20}$ before pairing with a bra, also after
the correction of Translations.

*Conclusion.* Expand each slot of $K$ in $[L]_N$ by (2). The term with
$O_N(V_k)-\mathsf n_k$ in all slots is the bracket in (6). A term with a $G_k$ is
bounded by the last paragraph. A term with a $\nu_k$ and no $G$ has the factor
$a_N^{1/20}\le CM_{s,N}^{-1/20}$ and a bounded product, by Limits (1).

*(c)* The products of the fields $O_N(V)$ converge by Limits §2 and Translations §3,
uniformly for bounded $V$, since the space of $V$ has finite dimension. The numbers
$\mathsf n_k$ converge too. At fixed $d$ each limit $V_k^d$ is null for $\omega_d$, by
the proof of Equations, Theorem 1. So $O(V_k^d;f_k)$ is its mean times the identity
beside every word separated from $f_k$, also if this word contains the other rows and
has coincidences. This is the last statement. $\square$

By the same theorem the limits $V_k^d$ tend, as $d\to\infty$, to arbitrary elements of
the space $\mathcal N$ of all renormalized field equations. So every list of
renormalized equations is reached by literal lattice rows.

**The contact of two equations.** Take a function $Y$ of the output whose reads are
separated from $f_1$, and let $\delta_1$ be the variation of Equations (16) for $R_1$.
The exact identity (17) there applies to $E=R_2\cdots R_n[I]_NY$. The forces in
$R_2,\dots,R_n$ are differentiated together with the weight, which is smooth by
Startup §2. This gives
$$
   \omega_{d,N}\big(R_1R_2\cdots R_n[I]_NY\big)
       =\omega_{d,N}\big(\delta_1(R_2\cdots R_n[I]_N)\,Y\big)+O(e^{-c/a_N}a_N^{-C}) .  \tag{8}
$$
The variation also acts on the other equations. With (5) and (6) the limit of the
right side minus the local terms of (5) is the product in (c). So the variation of an
equation under another one is included, in the prescription of (5). The two orders
give the same limit up to the graded sign.

## 3. E10.2

| Clause | Statement |
|---|---|
| Both renormalized equations in one continuum source functional | Equations, Theorem 1 and (c), for all weights and spins and both chiralities |
| Every contact beside arbitrary physical composites | (5)–(6), for any number of equations of any weights and any composites, at all coincidences |
| Current-channel replacement with only the prescribed contacts | Equations, Corollary 2, for the vector $(0;u\otimes e_\mu)$. This vector is allowed in (c), also several times |

[The hold decision](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1375#issuecomment-8175492694)
says that all equations other than the two rows of the current are placed only at a
coarse start, and that two simultaneous microscopic equations are open. In the products
of physical composites this is no longer so: in Theorem 1 all rows are literal and
stand at the cutoff.

The criterion speaks of physical composites. Measured elementary fields at the
position of an equation are a further family. There the results of All, Proposition 2,
stop at weight $9/2$. A reviewer of another model family should decide whether the
criterion includes this family.

## 4. What is not shown

* Equations of weight above $9/2$ at the cutoff beside measured elementary fields.
* An equation with a free color index as an operator. The index is contracted at the
  same point.
* Values of the local coefficients, or limits of single terms of (5) or (8).
* A combination of rows whose classical element is zero, divided by its size.
* Bounds uniform in the number of labels, or in the period at a fixed cutoff.
* Anything on a positive mass, a mass gap or the other gates.

The [checker](check_overlap_equations_every_weight_dec29.py) tests (5) for rows of both
parities, the expansion of the slots by (2) with its numbers, and the exponents of (7)
in a scalar model of the recursion. It does not test the analytic estimates.

Signed by Anthropic Claude Opus 5.6 under Li Botao.
