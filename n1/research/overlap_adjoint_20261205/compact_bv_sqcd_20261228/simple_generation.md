# A finite generating set for the local fields of a simple group

The adjoint of $SU(2)$ is the defining orthogonal three-space. In higher rank the step from two contractions to arbitrarily many letters in the [generation proof](../overlap_schedule_generation_dec26.md) needs a change. We give a bound using invariant polynomials of **finitely many ordinary commuting variables**. It also applies to the alternating slots. This gives a finite local generating set with no comparison to a previously constructed state space.

## 1. Statement

Use [Short distances](simple_short_distance.md), [Equations](simple_equations.md), [Positive products](simple_positive.md) and all their hypotheses. Write $V_w$ for the invariant polynomial readings of [Columns](simple_columns.md), including derivative and field-equation vectors. The following conditional results use the proofs of [Generation sections 2–6, 8](../overlap_schedule_generation_dec26.md), at the revision of [Start](simple_start.md), as estimates with the color changes in section 2. Impose the additional initial choices there. The algebraic assertion in sections 3–4 is independent of these estimates.

Let $V=\mathfrak g_{\mathbb C}$, $d=\dim V$ and $K$ any upper bound on the degrees of a homogeneous generating set of $\mathbb C[V^{\oplus d}]^G$. Such a finite $K$ exists. For example [the color bound](color_degree.md) gives $K=d^6$ in all types and $K=n^2$ for $SU(n)$. Set $k=\max(4,K)$ and for example
$$
                 W_G=k\left(2+\lfloor\sqrt{k/2}\rfloor\right).             \tag{1}
$$
Take a field $O(v;f)$ of weight $w>W_G$ and a neighborhood $\mathcal U$ of its support relatively compact in the positive time half-space. Given finitely many separated positive-time words $B_i$ a positive distance outside $\mathcal U$, at each sufficiently large interior level $q$ there is a combination $Y_q$ of $1$ and separated words in $\mathcal U$ of **at most two fields** of weights strictly less than $w$, such that
$$
          \max_i\|[(O(v;f)-Y_q)B_i]\|
                       \le C M_{0,q}^{-4/5}.                            \tag{2}
$$
Here $[\cdot]$ is the class in the reflection-positive state space on separated words. Hence the fields through $W_G$ generate this space, with simultaneous approximation beside any fixed finite set of spectators as in (2), if one drops the two-factor bound and requests any prescribed positive accuracy. For testing separated Schwinger functions the same approximation is valid in an arbitrary bounded region, by translation to a positive slab and pairing with the vacuum. Errors may be chosen after fixing the spectators and coefficients. In particular the tests against words through $W_G$ detect all null fields. The cutoff in (1) is intentionally loose.

## 2. Localized products

Here we record the precise part of the analytic input needed, also for current fluxes. Use $\lambda=1+\log\log x_q$, $K_q=\lceil\lambda^5\rceil$, $\epsilon_q=e^{-\lambda^4}$, $P_q=e^{\lambda^3}$ of Short distances, and $\eta=1/100$. At each index include the fixed finite lists of Generation section 2, with all invariant spin-color bases for the group and through the order of that index. Make the pre-ratio constants there, including the indicated finite products, at most $L(j)^{1/600}$ by choice of $L(j)$. Then impose all delay estimates of Short distances. For large interior $q$ choose $q'<q$ as large as possible with $R=M_{q',q}\ge e^{\lambda^{7/2}}$. Thus $q-q'\le K_q$, $\log R\le2\lambda^{7/2}$ and
$$
        P_q^C\le R^\eta,\qquad R^C(\epsilon_q+L_q^{-K_q/20})=o(1),
        \qquad P_q^C\le M_{0,q}^\eta                                 \tag{3}
$$
for each fixed $C$. Use single profiles $\varphi_o(x)=\varphi((x-o)/a_q)$ with fixed smooth compactly supported $\varphi$ and $O(c,\varphi)_o=O(I_q c;\varphi_o)$ in the notation of Short distances. In products require disjoint supports a distance at least $\delta a_q$ apart. Constants may depend on $\delta>0$ and on bounds on the indicated profile seminorms. We give the checks for the use of Generation.

1. At scale $q$ assign every entry of such a group to $o\in\Lambda_q$, joining it to the support. A descendant is within $C a_q$ of $o$, and a cover of size $n$ pays the sum over former roots within $C n b_q a_q$. Below $q$ use the ancestor of $o$ at each level. For the resulting arrays $G_s(I)$, with scalar values extracted, the recurrence is
$$
      G_s(I)=T_sG_{s+1}(I)+B_s(I),\qquad
      |B_s(I)|\le P_q^C\sum_{\pi:\,|\pi|\ge2}
                        \prod_{J\in\pi}|G_{s+1}(J)| .                  \tag{4}
$$
Here $T_s$ transports a single insertion. The absolute sums are over the group, with **no** factor $L_{s+1}^4$ for preimages. This follows from Columns section 5, and the unforced estimate through a fixed list from its section 2. Trivializing the links at the new root changes the color coordinates by isometries. All arrays, including winding parts and derivatives of the readings, use their full supports.

2. To subtract readings through $b$ in one parity choose the compact right inverse at $q$ and use the lifted right inverses $D_s$ and matrices $\mathsf M_s=P T_s D_{s+1}$ of Generation (6), with $P$ the readings through $b$. This is the single-root construction in that proof. For a column of weight $u$ the compact response divided by $L_{s+1}^{-u}$ is the invertible dilation $H_u$ up to $O(C_j/L_{s+1})$ in that and lower weights and is bounded by $C_j$ in the higher weights. The change from the compact column has all readings zero through $b$ and transmits at most $C_j L_{s+1}^{-b-1}$ times its norm. The first assertion follows from the principal alias and the second from the vanishing readings in Columns. The finite triangular inversion uses the dimensions and norms of these color spaces only. As in Generation choose the right-inverse bounds above the constants for both neighbors before the ratios. This gives $\|\mathsf M_s^{-1}\|\le L_{s+1}^{b+\eta/2}$. With $Q_s=G_s-D_sPG_s$ the term $T_sQ_{s+1}$ still has the extra power. For $|G_q|\le A$ and $|B_s|\le A M_{s,q}^{-\theta}$, $b+1/2<\theta\le b+1-\eta$, put
$$
   \ell_b=PG_q+\sum_{r_*\le i<q}
       (\mathsf M_i\cdots\mathsf M_{q-1})^{-1}P(T_iQ_{i+1}+B_i).
$$
The first usable order $r_*$ depends on $b$. The $Q_s$ recurrence is a geometric sum since $L_{s+1}^{\theta-b-1}\le L_{s+1}^{-\eta}$. The series in $\ell_b$ has summable power $b+\eta/2-\theta$. When $\ell_b=0$ the backwards tail formula in Generation (7) gives
$$
             |G_s|\le P_q^C A M_{s,q}^{-\theta}\quad(s\le q).          \tag{5}
$$
The finitely many earlier steps cost a constant. With $b$ below the first nonconstant weight this uses just the homogeneous estimate with exponent $b+1$.

3. For the coefficient of a single label or a pair, the maps $\mathcal R,S$ of Generation (9) have the very same bounds $P_q^C$, including for $S^{-1}$. At level $q'$ take the finite polynomial in the open fields, undo Gaussian Wick ordering and evaluate on the homogeneous polynomial test fields centered at the ancestor. The estimate needed here is the comparison with the free Gaussian step **before** integrating the open fields, proved in Short distances section 3. The scalar part can be omitted. In the decomposition $C_t=\mathsf T C_{q'}\mathsf T^{\rm t}+N$ at $t=q+2K_q$, the two terms and the identity hold separately for each color, with identity color transport in the flat basis. The cumulant for a pair has at least one line of $N$ connecting the labels. All other cross-lines use the full $C_t$. Equivalently subtract the graphs having only $\mathsf T C_{q'}\mathsf T^{\rm t}$ lines between the two labels. The ordered Grassmann sign is unchanged by the split. Each such slow line has size at most $P_q^C R^{-\Delta-\Delta'}\le P_q^C R^{-3}$ by the two single-letter estimates in that proof. The continuum covariance in the remaining graphs is exactly (1) of Short distances, with any fixed metric change applied in both the labels and the contractions. Repeated color sums cost a constant on this fixed list. Polynomial reproduction and translation to the ancestor give $S\operatorname{diag}(R^{-u})$ with unit diagonal in $S$, since the coefficient of a drop $u\to u'<u$ is bounded by $C'_j M_{q',s+1}^{-(u-u')}$ after removing the new power. This is summable, including multiple drops. Thus
$$
       \mathcal R G_{q'}=S\operatorname{diag}(R^{-u})\tau
                           +O(R^{-2w}),\qquad
       |\tau-\tau^0|\le P_q^C R^{-3} .                                \tag{6}
$$
Here $w$ can be any fixed sufficiently large truncation for the lists, and $\tau^0$ is the Taylor coefficient of the free Wick field for one label or of all cross-contracted graphs for a pair. Use (3) to absorb the comparison errors.

4. For a profile $\psi$ of integral one, the map $\mu_\psi$ on free one-label coefficients is triangular with diagonal one by ordinary translation. Hence the subtraction $O(d,\psi)_o$ that makes $\ell_b$ zero is unique for large $q$, with $|d|\le P_q^C$ and error at most $P_q^C R^{b-\theta}$ from $\mu_\psi^{-1}(\tau^0)_{\le b}$. Indeed if $\ell_b=0$, apply (5) at $q'$ and invert (6) through $b$, including the higher-weight terms at cost $P_q^C R^{-1}$. Applied to $O(d,\psi)_o$ alone this gives injectivity and thus bijectivity into the space of readings of the same dimension. Applied to a difference, the error includes a factor $1+|d|$, absorbed using (3). This argument is linear in a sum of labels. For a pair first tune the two singletons through $w_i-1$ and then the pair through $w$, assuming $w_1+w_2\ge w+1$. Use (4)–(5) with $\theta_i=w_i-\eta$ and $\theta_{12}=w+1-3\eta$. The free singleton corrections below $w_i$ vanish for homogeneous inputs. The final $d_{12}$ differs from $\mu_\psi^{-1}(\tau_{12}^0)_{\le w}$ by $O(P_q^C R^{-1/2})$. For a single homogeneous input tuned through its own weight use $\theta=w+1-\eta$.

5. The error in state norm for the resulting product, with its scalar cumulant removed and beside the $B_i$, is at most $C P_q^C M_{0,q}^{-\theta+\eta/2}$ by Generation (17). In that argument the weight $M_{\max(s,l_0),q}^{\theta_I-\eta/2}$ per subset below $q$ uses precisely (5) and $\theta_1+\theta_2\ge\theta_{12}+\eta$. Above $q$ use the separated bound in Short distances section 2. For terms touching different cells or spectator groups, take the sum over their label sets inside the supremum over roots in [Positive products (5)](simple_positive.md). The cost of changes of weights and of all fixed spin and color lists is absorbed by the cover gain $e^{-c(u-1)M_{0,s}^{19/20}}$ for $u$ touched groups. The lower bound needed after filling the period is [Vacuum (4)](simple_vacuum.md). Restore the translation scalar prescription by adding constants and products of shorter lists on the separated supports. In a **fixed box** for an estimate of a centered pairing with separated spectators one can instead use (5) directly at zero. A join with a spectator at $s$ costs the same spare exponential in $M_{0,s}$, and the sum in $s$ is finite. The denominator there need only satisfy $D_{A,i}>0$.

We have used the input estimates of Generation through its Proposition 1. None of the invariant-tensor spanning assertions of its section 7 is used in this transfer.

## 3. A color lemma

Every invariant multilinear form on $V^m$ is a sum of products of invariant multilinear forms on **disjoint sets of arguments**, each of arity at most $K$. There are no factors of arity one.

First, finite generation on $d$ copies follows by the usual Hilbert argument. The ideal generated in the polynomial ring by all positive-degree homogeneous invariants has a finite sublist of these generators by Noetherianity. Write a positive-degree invariant in their ideal, take homogeneous components and average the coefficients over the compact group. The coefficients are now invariants of smaller degree. Induction proves algebra generation. We can use the invariant metric to identify $V$ and its dual.

Here is the polarization step without a bound on the number of copies. The degree-$m$ polynomial space on $V^m$ is linearly spanned by $m$-th powers of linear forms, by polarization in characteristic zero. Every such form can be written
$$
             \sum_{a=1}^d e^a\!\left(\sum_{b=1}^m t_{ab}v_b\right)
$$
for a fixed dual basis $e^a$. Take the Reynolds average of the power. Averaging commutes with the displayed substitution of $d$ combinations, so the result is a substitution into an invariant on just $d$ copies. Express it in the chosen homogeneous generators. Extract the coefficient of $\prod_b z_b$ on replacing $v_b$ by $z_b v_b$. Each factor is now multilinear on its own subset of at most $K$ arguments. Those subsets are disjoint and exhaust the arguments. Averaging fixes the form we started with. An invariant linear functional is zero by simplicity. This proves the lemma.

The color arguments were distinguishable in this proof. Apply the resulting identity of ordinary tensors to the ordered jet slots and **then** use the symmetric or exterior product. In particular no polarization of an odd variable into commuting copies is being assumed. A vanishing term in the resulting spanning list can always be retained with coefficient zero.

## 4. Spanning by two-label coefficients

Modulo total derivatives and free equations, consider the span of the weight-$w$ components of $\tau_{12}^0$ for two homogeneous inputs with
$$
             w_i<w,\qquad w_1+w_2\ge w+1 .                            \tag{7}
$$
A nonzero separation $\xi$ of the two points is allowed by approximating deltas with disjoint profiles. This is a finite-dimensional linear span and hence closed. At that separation the coefficient is the sum of the Taylor terms of weight $w$ with at least one contraction. We claim this span is the full quotient for $w>W_G$.

In the on-shell jets use the four classes $X_\pm,F^\pm$ of engineering weights $3/2,2$. On each color the level-$g$ jet dimensions are $(g+1)(g+2)$ and $(g+1)(g+3)$ respectively by [Operator counts](operator_counts.md). The only lines are between dual classes $X_+,X_-$ or $F^+,F^-$. The jet test of Generation section 7 applies unchanged. At $\xi\ne0$ the contractions of a level-$h$ letter with the whole level-$n$ dual space separate it for $n\ge h$. Indeed Euler homogeneity propagates vanishing downwards to all orders $\le n$ at $\xi$. After removing an invertible spin matrix the kernel of a level-$h$ letter is a polynomial of degree $h$ in $x^{-1}$ in quaternionic coordinates, by the displayed kernel factorization in that proof. Such vanishing implies the zero kernel, hence the zero letter by irreducibility. All these tests are in spin space.

It suffices to span monomials
$$
                T_t(\ell_1,\ldots,\ell_m)
                   =t_{a_1\ldots a_m}\ell_1^{a_1}\cdots\ell_m^{a_m}.
$$
Use increasing $m$, and for fixed $m$ decreasing largest single-letter weight $\lambda_*$. Multiple lines leave fewer letters than one line, hence are already treated. For two letters the only color tensor is the invariant metric. Up to derivatives put all derivatives on the first. Use the two-letter constructions of Generation section 7. To specify the needed cases, for $X,X$ of the same chirality and derivative order $g$ one uses an auxiliary curvature pair of orders $0,g-1$ in the two vertices. For opposite chiralities use an auxiliary pair of spinors of orders $2,g-1$. In this latter case $g\ge3$ here and contracting the two original spinors would leave weight larger than $w$. For $F,X$ and $F,F$ use an auxiliary spinor pair of orders $0,g$, choosing the chirality in the first vertex equal to that of the target spinor in the second vertex when present. In the two-curvature case an unwanted line between the target curvatures leaves a two-spinor coefficient already treated. The nonzero contraction leaves the degree-$g$ Taylor coefficient in $\xi$ of the first letter times the second at zero. Varying $\xi$ in an open set spans all the derivatives. In each case (7) holds here. A double contraction has no positive weight.

For $m\ge3$ let $\ell_1$ be a highest letter of order $g$ and base field $Z'$. First suppose that some class $\mathsf C$ has a level $h$ of maximal weight less than $\lambda_*$, with fewer than $\dim\mathsf C_h$ other letters of this class. If $\ell_1$ is a curvature allow only spinor classes in this choice. Set $n$ the smallest level of the dual field $Z$ with $|Z|+n>\lambda_*$. The preceding test gives a letter $\ell'$ of level $h$ and a combination $Z_e$ of level-$n$ derivatives with contraction one against $\ell'$ and zero against every other letter of class $\mathsf C$ in the monomial. Indeed these latter contraction vectors span a space of dimension less than $\dim\mathsf C_h$. Use
$$
             Z_e\cdot Z',\qquad T_t(\ell',\ell_2,\ldots,\ell_m).
$$
The first input has weight at most $\lambda_*+5/2<w$ and the second has weight $w-\lambda_*+|\ell'|<w$. Their sum exceeds $w+1$. A line from $Z'$ leaves $Z_e$ of weight larger than $\lambda_*$, and the only remaining line gives the desired Taylor coefficients, up to the known Koszul sign. Vary $\xi$ as before. If a proposed expression vanishes by the exterior rule, the contraction identity itself expresses the desired coefficient in the span of the previously treated terms.

If no such class exists, the two spinor and two curvature counts give
$$
 \begin{array}{ll}
 X,\ g\ge1:&m-1\ge 2g(2g+3),\\
 F,\ g\ge0:&m-1\ge 2(g+1)(g+2).
 \end{array}                                                         \tag{8}
$$
The remaining case is $X$ of order zero. Thus $\lambda_*\le 2+\lfloor\sqrt{m/2}\rfloor$ in all cases. For $m\le k$ the weight would be at most (1), so $m>k$. By section 3 take $t$ to be a product of at least two tensors. Choose a smallest factor on $A$ and put all others on $B$. We have $|A|\ge2$, $|B|\ge\lceil m/2\rceil\ge3$, where vertical bars on **sets** count letters. Pick $b\in B$, choosing a highest letter if none is in $A$. Set $\zeta=\lambda_*+1/2$, and choose dual letters $z,z'$ of common weight $\zeta$ having nonzero contraction at $\xi$. They are curvatures when $\lambda_*$ is half-integral and spinors otherwise. Take
$$
   c_1=T_{t_A}(\ell_A)\,(\ell_b\cdot z),\qquad
   c_2=T_{t_B}(\ell_{B\setminus\{b\}},z') ,                          \tag{9}
$$
placing $z'$ at the slot of $b$ and accounting for the permutation of all odd slots. The sum of weights of $A\cup\{b\}$ is at least $\lambda_*+3>\zeta$. The sum for $B\setminus\{b\}$ is at least $\tfrac32(\lceil m/2\rceil-1)>\zeta$. For $g=0$ the last strict inequality follows from $3>5/2$. For $g\ge1$ substitute either lower bound in (8). Thus (9) satisfies (7), with sum $w+2\zeta$.

The single line $z,z'$ reproduces the original color tensor, times a nonzero scalar, with **no Taylor derivatives needed**. Every competing single line leaves weight strictly larger than $w$ even before Taylor expansion. More than one line leaves fewer than $m$ letters. This finishes the induction. It avoids a classification of primitive invariant tensors at the small arities.

## 5. Passage back to the interacting fields

Use the distance to the space of approximants in (2), maximized over the finitely many spectators **before** taking the infimum over the common approximant. This is the seminorm of Generation (24) with two factors allowed. For a fixed profile of integral one, the tuned two-label coefficient in section 2 gives an element of seminorm at most $P_q^C M_{0,q}^{-(w+1)+8\eta}$ in each of the directions of section 4, up to a change of those directions by $o(1)$ in the free coordinates. The additional lower labels and all number terms in the tuning have zero seminorm. For free equation vectors and derivatives, use [Equations (1)](simple_equations.md) on the full list including derivatives of the test. A vector in the free kernel differs by $O(\epsilon_q)$ from a pulled-back interacting null vector. Its actual field is a number beside every separated test, hence has zero seminorm. The $(w,0)$ parts of these free kernel vectors span the extra equations and derivatives used in section 4.

Select a finite spanning set. In the level-$q$ coordinates the top block of $E_q$ of Short distances is invertible with both norms at most $P_q^C$. The rest has lower field weight, including profile derivatives on lower fields. The perturbed spanning set has a bounded right inverse at large $q$ **before** applying this common top block. Thus every normalized thin field on the chosen profile has seminorm at most $P_q^{C'} M_{0,q}^{-(w+1)+8\eta}$. Use the one-label tuning in section 2 to allow every profile in the bounded family. These are steps 1–4 of Generation section 8. Finally insert a smooth partition of unity in cells at $q$. At most $C M_{0,q}^4$ cells are used, and the top component of the lift costs at most $C M_{0,q}^{w-4+\eta}$ by Columns. Their product with the last error is $O(M_{0,q}^{-4/5})$ by (3). This proves (2).

Iterate this local replacement, choosing the neighborhoods disjoint from the remaining supports and allowing the other fields as spectators at each step. At a given largest weight its multiplicity drops in each resulting word, and the allowed weights decrease in half-integer steps. Each replacement is a finite linear combination with a tolerance chosen after the preceding coefficients are fixed. This proves the asserted approximation and detection properties. It gives no uniform bound on the lengths or coefficients in a final expansion. In particular no claim that the same 30 fields suffice in all types follows from the argument.

[Finite checks](check_generation.py) test the weight inequalities, an alternating polarization and a contraction preserving a symmetric cubic color tensor.
