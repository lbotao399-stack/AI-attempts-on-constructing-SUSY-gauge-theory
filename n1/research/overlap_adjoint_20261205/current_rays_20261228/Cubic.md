# The last scalar at the cubic bound

**Theorem.** Use the polynomial complex and notation of [Shears](Shears.md), with the nonzero parameter $\rho$ of [Incoming](Incoming.md). For every $r\ge1$, $h\ge0$ and
$$
                         j+3\le c(r+1)
$$
the evaluated product space equals the evaluated incoming image,
$$
                 \mathcal P_{r,h,j}=I^\rho_{r,h,j},                 \tag{C1}
$$
except for $(r,j)=(5,8),(7,14)$ with odd $h$. Each exception gives a single scalar in the quotient. This removes the possible scalar multiplicity in (S3) at all higher lengths. No injectivity of restriction above the minimum is assumed.

As a consequence the scalar Hamiltonian differential of [Hamiltonian](Hamiltonian.md) is onto at $j+3\le c(r+1)$ outside these two pairs. Indeed take $h=r$ and lift an arbitrary scalar wedge times $t^r$ by a product of the $Z$'s of [Pencil](Pencil.md). Apply (C1) and (H6) with $\rho=2$. The outgoing scalar map vanishes by cost throughout this range. The third minimum exception $(2,2)$ of (H3) is outside it.

The conclusion for the physical comparison is a deduction of the product dimension in (I2). One must still bound the complement of the products, and treat the other even counts separately.

## 1. Two tests on the minimum

By [Ratios](Ratios.md) we need only treat equality with $h>0$ and $r+h$ even. Set
$$
 m=r+1=D_{b-1}+s,\quad c=c(m),\qquad d=b-1,\qquad k=s-2 .
$$
Here $D_a=a(a+3)/2$ and $1\le s\le b+1$. The quotient in question is a trivial $SL_2$ representation and is covered by (R3). Its dimension is zero unless $\Lambda^s W_b$ contains $W_3$, where $W_n$ is the space of binary forms of degree $n$. By parity both $b$ and $s$ must be odd. The cases $b\le3$ follow from the minimum calculation (H3), (H6) and [Incoming §3](Incoming.md#3-a-general-consequence-at-minimum-cost). Indeed $b=1$ gives no such copy and the only pairs for $b=3$ are the two stated exceptions. For $b\ge5$ neither $\Lambda^1 W_b$ nor $\Lambda^b W_b$ contains $W_3$. Hence
$$
                    b\ge5,\qquad 3\le s\le b-2 .                    \tag{C2}
$$

Fix a linear functional $\lambda$ on the quotient. We evaluate it only on classes of products. Let $V_n=W_n^*$ be the span of the scalar odd coordinates of order $n$, with the evaluation pairing on Taylor coefficients. Filling all layers through $d$ gives a fixed invariant volume element $L$ in their exterior algebra. Suppress the common scalar factor $t^{h-1}$ in all minimum restrictions below. For every cubic $g$ define an alternating tensor $F_g\in\Lambda^s W_b$ by
$$
 \langle F_g,A\rangle=\lambda([K_g U]),\qquad R_0 U=L A,\qquad
                              A\in\Lambda^s V_b .
$$
Here $U$ is a cycle at $(m,h-1,c)$, with the suppressed power of $t$ understood. This is well defined by [Minimum](Minimum.md), the product lifts of Pencil and the anticommutation of $K_g$ with $\delta$. The tensor depends linearly on $g$. By (R3) it suffices to prove that every $F_g$ is zero.

Use the equivariant linear list of odd jets
$$
            Z_n(z)=\frac1n [z_1J_1+z_2J_2]_n,\qquad n>0 ,
$$
where brackets extract a homogeneous part. Then $D_\rho Z_n=S_n$ and $R_0 E Z_n=t x_n$, with $x_n$ the scalar odd series in order $n$. For any list $R$ of length $m-2$ in odd letters, even count $h-1$, and cost $c-2b$ or $c-2b+1$, the classes $[E D_\rho R]$ vanish. Their costs are at most $c-2b+3<c-b=c(m-1)$. Thus $\lambda$ kills every product of a curl coefficient with $R$ in its target counts, by varying the corresponding $B$ coefficient times $R$ and using $\rho\ne0$. Products with boundaries remain boundaries here since all factors are closed.

Write $\{f,u\}=f_{,1}u_{,2}-f_{,2}u_{,1}$ for the polynomial bracket, with coefficient variables placed on the right. Let $L_g^\rho=D_\rho k_g+k_g D_\rho$ as in (R1). Applying (R2) coefficientwise to $Z_n R$, of counts $(r,h,c-2)$, gives
$$
 \lambda([K_g E(S_n R)])=
    \lambda([E(\{g,Z_{n-1}\}R)])
          +\lambda([E(Z_n L_g^\rho R)]) .                         \tag{C3}
$$
Indeed the discarded term on the left is $K_g$ of a boundary. In $L_g^\rho Z_n$ the difference from $\{g,Z_{n-1}\}$ consists of curls by the gradient quotient in Ratios §1. This proves (C3) without differentiating any relation in cohomology. Also $R_0 E L_g^\rho$ acts on a restricted product by $x\mapsto\{g,x\}$ and $t\mapsto0$. This follows on $S$ by zero divergence, on $J$ by (R1) with constant even series, and on $B$ immediately.

At the minimum $c-2b=c(m-2)$ form the tensor
$$
 T\in W_{2b-3}\otimes\Lambda^k W_b,\quad
  \langle T,A\rangle=\lambda([E(Z_{2b-3}R)]),
       \qquad R_0 E R=L A,\quad A\in\Lambda^k V_b .                \tag{C4}
$$
The same minimum argument makes this well defined and $SL_2$ invariant. Form slots of $T$ are denoted $(z;y_1,\ldots,y_k)$, and the $y$'s are interchangeable with the alternating sign.

**First test.** Use (C3) with $n=2b-2$ and $R$ as in (C4). The last term vanishes since the cost of $L_g^\rho R$ is below the minimum. On the left only a pair of degree-$b$ letters can contribute. Pairing the coefficient formula (P1) with $F_g$ applies the polynomial bracket to its first two slots and retains the other $k$ slots. In particular the result, up to a fixed nonzero convention factor, is
$$
                  \{g(z),T(z;y_1,\ldots,y_k)\}_z .                \tag{C5}
$$
To see the normalization directly, on a simple two-form $u\wedge v$ the paired coefficient is the sum over $i<j$ of the determinant times $u_i v_j-u_j v_i$, which gives $\{u,v\}$. Contracting against the remaining $k$ slots gives the same rule.

As a polynomial in its slots $F_g$ is divisible by the determinant of every pair, by alternation and equal homogeneity. On the chart of vectors $(1,t)$ this is ordinary divisibility by the Vandermonde product. The bracket of two degree-$b$ slots on the diagonal is $b$ times the difference of their affine derivatives there. It removes their mutual determinant, leaving two factors of the difference from **each** remaining variable. It follows that (C5) vanishes to order at least two at $z=y_i$ in the affine chart. Taking $g=z_1^3$ gives the same order of vanishing for the affine derivative of $T$ in $z$. Taking $g=z_1^2 z_2$ gives it also for $T$, since $2b-3>0$. Hence $T$ itself vanishes to order at least three, for every $i$. In particular at $e=(1,0)$,
$$
     T_e=T(e;\cdot)\in\Lambda^k V,\qquad
     V=\operatorname{span}\{z_1^{b-u}z_2^u:3\le u\le b\}.           \tag{C6}
$$

**Second test.** Use (C3) with $n=2b-3$ and $R$ of cost $c-2b+1$. We shall use only restrictions with one vacancy in layer $d$ and $s-1$ letters in layer $b$. They are tensors in $W_d\otimes\Lambda^{s-1} V_b$, written as linear combinations of
$$
                         (\iota_w L) A,\qquad
                   w\in W_d,\quad A\in\Lambda^{s-1}V_b .
$$
Here $\iota_w$ is contraction in the layer $d$. No assertion that every such tensor has a product lift is required. For any cubic $g$ with a double zero at $e$ the first term on the right of (C3) vanishes at $e$. The two remaining terms give equality, up to a fixed sign, of the following linear functionals on the **available restrictions**:
$$
  \{w,F_g(\cdot,A)\}(e)
    \qquad\text{and}\qquad
  \langle\{g,w\}\wedge T_e,A\rangle .                             \tag{C7}
$$
Here $F_g(\cdot,A)$ pairs the last $s-1$ slots with $A$. On the left of (C3), the added pair must fill the vacancy and add one top letter, giving the bracket with $w$. On the right the degree drops by one and the result is at the minimum. Only changing a top letter to fill the vacancy contributes. The coefficient is evaluation of this letter on $\{g,w\}$. Its alternating contraction against $A$ gives the second expression of (C7) by (C4). All reordering signs outside the displayed exterior operations depend only on the layer sizes. We use (C7) only when one side vanishes.

## 2. Generating the tests with actual lists

Write $w_i=z_1^{d-i}z_2^i$ and $v_u=z_1^{b-u}z_2^u$ for monomial bases and $v_u^*$ for coefficient extraction. Choose any $s$ distinct vacancies $H$ in the layer $d$. Begin with the minimum wedge of length $D_d-s$ having those vacancies. Its required even count $h-1$ has the correct parity because this length differs from $m$ by $2s$. It has a product lift at that count by Pencil, also when $h=1$.

Multiply by $s-1$ copies of any coefficient combination of $S_{2b-3}$. On the constant axis every surviving new pair has one index in layer $d$ and one in layer $b$. The lower layers are full and each pair costs $2b-1$. Thus for arbitrary parameters $q_a$ the available restrictions include, up to a common nonzero factor, the alternating sums
$$
  \sum_{i\in H}(-1)^{\operatorname{pos}(i)}
         w_i\otimes\bigwedge_{l\in H\setminus\{i\}} M(w_l),\qquad
 M(w_i)=\sum_{u=0}^b (du-bi)q_{i+u-1}v_u^*.                       \tag{C8}
$$
Use increasing order in $H$ with positions starting at zero. The entry comes from $\{w_i,v_u\}$, and a coefficient outside the possible indices has zero multiplier. All bijections of the $s-1$ copies produce the same sign after sorting both sets of slots, giving a factor $(s-1)!$. The remaining sign is the alternating sign of the omitted vacancy. One can also use different combinations in the separate factors, by polarization.

First take $H\subset I=\{2,\ldots,d\}$ and $g=z_1z_2^2$. The left side of (C7) vanishes for each term. The right side involves only $v_{j+1}$ for $j\in I$ by (C6) and
$$
                   \{g,w_i\}=D_i v_{i+1},\qquad D_i=3i-2d .
$$
The restriction of $M$ therefore uses the square matrix
$$
     A_{ij}=a_{ij}q_{i+j},\qquad a_{ij}=d(j+1)-(d+1)i,\qquad i,j\in I .
$$
Viewed as a map on form slots, $A:V\to\mathbb C^I$ has row $i$ equal to evaluation against $M(w_i)$. Write $e_i$ for the coordinate basis of $\mathbb C^I$. The vanishing for every choice of $H$ says exactly that
$$
             \sum_{i\in I}e_i\wedge A(D_i v_{i+1})
                                \wedge(\Lambda^k A)T_e=0 .
$$
The only zero $a_{ij}$ is $a_{dd}$ by coprimality. In particular setting $q_{d+2}=1$ alone gives an invertible matrix. Applying $A^{-1}$ to the exterior factors and clearing one determinant gives the polynomial identity
$$
      \left(\sum_{i,j\in I}
          (\operatorname{adj} A)_{ij}D_j\,
              v_{i+1}\wedge v_{j+1}\right)\wedge T_e=0             \tag{C9}
$$
for all $q$, including singular matrices. Here $\operatorname{adj}$ is the classical adjugate.

## 3. A two-index calculation

We prove $T_e=0$. Fix $p\in I$ other than $d-1$ and set $q_{p+1}=q_{p+d+1}=1$, all others zero. A parameter whose index lies outside the matrix has no effect. Row and column $p$ vanish. On the indices below $p$ and on those above $p$ the matrix is antidiagonal in each block. Both blocks are invertible. The exclusion $p=d-1$ keeps the last block from being the singleton with entry $a_{dd}=0$. Let $c_p\ne0$ be the complementary determinant, so $\operatorname{adj} A=c_p e_p e_p^t$ in these coordinates.

For $l\ne p$ let $m'$ be the column matched with $l$,
$$
       m'=\begin{cases}
                p+1-l,& l<p,\\
                p+d+1-l,& l>p .
          \end{cases}
$$
Vary $q_{p+m'}$ to first order. The determinant has derivative zero since the perturbation has no $(p,p)$ entry. Differentiating both adjugate identities shows that the only possibly nonzero off-diagonal derivatives are
$$
     (\operatorname{adj} A)'_{pl}=-c_p a_{pm'}/a_{lm'},\qquad
     (\operatorname{adj} A)'_{lp}=-c_p a_{m'p}/a_{m'l}.
$$
Indeed the products with the old adjugate use only the perturbed row and column $p$, and inversion on either complement block matches $m'$ with $l$. The diagonal does not affect the wedge. Thus
$$
     v_{p+1}\wedge v_{l+1}\wedge T_e=0
     \quad\text{if}\quad
     P(p,l,m')=D_l a_{pm'}a_{m'l}-D_p a_{m'p}a_{lm'}\ne0.          \tag{C10}
$$

For $i>l$ take $u=i+1-l$ and $v=d+1+l-i$. These are the matched columns for the two possible choices of missing row. The polynomial $P$ changes sign on exchanging its first two arguments. Substitution gives
$$
 P(i,l,u)-P(i,l,v)
      =(l-i)d(u-v)\big(3d(i+l-d)-5d-7\big) .
$$
The last factor is odd since $d$ is even. If neither missing row is forbidden, (C10) follows for this pair unless $i-l=d/2$. If $i=d-1$ use $p=l$ instead. With $a=d-l\ge2$,
$$
       P(d-1,l,v)=(l-d+1)d\big((8a-22)d-3a^2+10a-14\big).
$$
The last factor equals $-6d-6$ at $a=2$, and $2d-11$ at $a=3$. For $a\ge4$ use $d\ge a+2$ to bound it below by $5a^2+4a-58>0$. If $l=d-1$ then $i=d$, $u=2$, and only $p=d$ is available. Direct substitution gives
$$
               P(d,d-1,2)=d(3d^3-14d^2+9d+14)>0.
$$

This is $72$ at $d=4$ and positive termwise after grouping the two leading powers for $d\ge6$.

Suppose a coefficient of $T_e$ on indices $J\subset I$ is nonzero, using the basis $v_{j+1}$. Every pair disjoint from $J$ must evade (C10), since for a fixed such pair the factor it produces in the wedge determines $J$ uniquely. By (C2) the complement has size $b-s\ge2$. All its pairwise differences must be $d/2$. Hence it has exactly two elements $i>l$ and $k=b-4$. Invariance of $T$ under the diagonal torus gives
$$
                 2b-3+\sum_{j\in J}\big(b-2(j+1)\big)=0 .
$$
Here evaluation at $e$ retains only the first-slot monomial $z_1^{2b-3}$. Summing the weights for $I$ and removing the two missing indices gives $2(i+l)=3d-4$. Together with $i-l=d/2$ this forces $i=d-1$, which was already covered. This contradiction proves the desired vanishing. By invariance the same holds at every nonzero point, so $T=0$.

## 4. Recovering all slots

With $T=0$ the first functional in (C7) vanishes on all available restrictions. Fix a cubic $g$ with a double zero at $e$. Take $H$ consisting of one of the indices $0,1$ and $s-1$ other indices in $\{2,\ldots,d-1\}$, possible since $s-1\le b-3$. In (C8) only the omission of the chosen low index can contribute to the first functional, because $\nabla w_i(e)=0$ for $i\ge2$.

Here is why the top wedges in that term span all of $\Lambda^{s-1} V_b$. Fix increasing other indices $i_1,\ldots,i_{s-1}$. For an arbitrary increasing target $u_1,\ldots,u_{s-1}$ in $[0,b]$ take the coefficient of the product of the distinct parameters $q_{i_a+u_a-1}$ in the wedge of the rows. The ordered assignment gives the desired wedge with nonzero coefficient $\prod_a(du_a-bi_a)$ by coprimality and $0<i_a<d$. In every other assignment the resulting second indices have strictly greater sum of squares. Indeed the costs $t_a=i_a+u_a$ are strictly increasing and $\sum_a(t_{\pi(a)}-i_a)^2$ is strictly minimized by the identity permutation by rearrangement. Drop out-of-range and repeated indices. Descending induction on the sum of squares proves the span. This calculation uses just the rows occurring after the low omission.

Taking both low indices shows that the entire gradient of $F_g(\cdot,A)$ at $e$ vanishes for every $A$ when $g$ has a double zero there. By simultaneous equivariance the same implication holds at every point. On the affine chart write $f_g(t)=F_g((1,t),A)$. Both its value and its derivative vanish if $g(1,t)$ and its derivative vanish, using homogeneity for the value. Linearity gives polynomials $a(t),b_1(t)$ with
$$
                  f_g(t)=a(t)g(1,t)+b_1(t)\frac{d}{dt}g(1,t).
$$
For example take $a=f_{z_1^3}$ and $b_1=f_{z_1^2 z_2}-t a$. Differentiating and testing a double root with nonzero second derivative shows $b_1(t)=0$ everywhere. Hence for fixed values of the other arguments the dependence on $g$ is a multiple of evaluation at the first point. Alternation gives the same conclusion at the second point. At distinct points the two evaluations on cubics are independent. The polynomial $F_g$ is therefore zero, first on a dense set and then identically. This kills every functional $\lambda$ by (R3) and proves (C1).

## 5. Arithmetic controls

[The integer test](cubic.py) forms the cofactor derivatives by replacing one row in each signed minor, independently of the inverse formula. It compares the entries through $b=15$ and checks the two-index identities for $d=4,6,\ldots,200$. It also expands the mixed assignments in §4 through $b=11$. The [output](cubic.txt) records 19,964 signed comparisons, 661,650 index pairs and 2,558 triangular lifts. Adding in place of subtracting the transposed entry produces 354 errors. The test also detects the singular last block when the excluded pivot is used. The all-length conclusion uses the proof above, with no rank extrapolation.
