# Multiplying the equations by local polynomials

We identify the null space in [Short distances](simple_short_distance.md) at every weight. The argument also gives a finite prescription for the differentiated spectator terms. This is a result about renormalized identities. In particular an ordinary equation of motion can be zero at separated points and still give nonzero delta functions in a product.

## 1. Result

Use all the conditions of Short distances and [Normalized Ward equation](simple_breaking.md), including the choice of simple color, the selected sequences and the analytic inputs. We use the proof estimates in [Equations sections 2–4](../overlap_schedule_field_equations_dec26.md) and [the full two-deletion formula](../overlap_composite_contacts_dec25.md) at the revision of Start. We specify the changes below. Keep all labels in $\mathcal V$ with total weight at most $w_*$ of one parity, using their full coordinates before imposing derivative relations. $\mathcal N$ is the space of labels giving a multiple of identity beside separated physical fields. $\mathcal N^0$ is the free kernel described in Short distances section 4. Let $\Pi_U$ be orthogonal projection on a coordinate subspace $U$ in any fixed Euclidean norm.

**Conditional theorem.**
$$
   \dim\mathcal N=\dim\mathcal N^0,\qquad
   \|\Pi_{I_q^{-1}\mathcal N}-\Pi_{\mathcal N^0}\|\le C\epsilon_q .   \tag{1}
$$
Every element of $\mathcal N$ still gives that multiple of identity beside the separated spectator class of the normalized Ward equation, including its allowed internal coincidences and fixed-level observations. For an equation colliding with physical fields the prescription is (9) below.

In particular the number of independent nonconstant components of weight at most $w_*$, **keeping derivatives as fields**, is the cumulative on-shell count in [Operator counts](operator_counts.md#3-exact-pure-examples). The first even count through four is $6+69=75$. The first odd count through $9/2$ is $24+160=184$ for $A_2$ and $24+156=180$ for $A_1$. In contrast, imposing the interacting equations by using the *same coefficients* as those of the free linear equations would in general not give (1).

## 2. Exact equations in the centered variables

Take an orthonormal basis in the reading metric of Start. Let $\mathcal X_\nu^a$ be the two link derivatives of Current, now in that basis. In this section
$$
       \zeta=\frac1{2\beta_{\rm bare}},\qquad
       E_\nu^a=\zeta\,\mathcal X_\nu^a\log W_g,\quad
       \dot D=\mathcal X_\nu^a D,\quad B=\dot D C^{-1},\quad
       K=(1-D)C^{-1}.
$$
Indeed the field strength components in the physical metric are $\sqrt{2l}$ times the reading components and the physical generator is $1/\sqrt{2l}$ times the reading generator. Thus the multiplier in this equation is $(g_0^2/2)/(2l)=\zeta$. Use $W_g E_\nu^a=\zeta\mathcal X_\nu^a W_g$ at all links. The notation $X$ and the order of letters are those of [Local mass (1)](local_mass_norm.md). A left deletion $\partial_i$ passes the preceding letters with a minus sign per letter. Use the following operators on words, with repeated slot indices summed:
$$
       L_i Y=(DX)_iY-K_{ij}\partial_jY,\qquad
       L_{\nu,a}Y=
         \left(E_\nu^a+\zeta\big[-\tfrac12 X^T C\dot D X+
                                 \tfrac12\operatorname{Tr}\dot D\big]\right)Y
           +\zeta\left(\dot Y-(\dot DX)_j\partial_jY+
                                   \tfrac12 B_{jk}\partial_j\partial_kY\right).
                                                                    \tag{2}
$$
The expectation of each is zero for all finite words, differentiable in the varied links when required. The first identity holds before link integration. The second uses invariance of Haar and differentiation of the full occupied polynomial. One direct verification is to pass to the centered auxiliary Gaussian of Regulator, differentiate $CD$ in the original quadratic and move both occurrences of the original spinor through the word by auxiliary Gaussian contraction. The internal contraction gives $\tfrac12\operatorname{Tr}\dot D$, the two ways of contracting with one spectator give $-(\dot DX)_j\partial_j$, and double contraction gives $\tfrac12 B_{jk}\partial_j\partial_k$. This is the identity of Composite contacts with all spin and adjoint indices retained. Skewness of $B$ follows from charge symmetry. Changing to field order costs the relative factor $i^2$ on changing the slot count by two. No inverse is used, including in the trace term.

For a stencil $\mathsf P$ of definite parity, put the equation *inside* the polynomial by applying (2) to $\mathsf P$. Its action on a further word $Y$ then gives the exact identities
$$
 \begin{aligned}
  \omega_N((L_i\mathsf P)Y)
      &=(-1)^{|\mathsf P|}\omega_N(K_{ij}\mathsf P\,\partial_jY),\\
  \omega_N((L_{\nu,a}\mathsf P)Y)
      &=-\zeta\,\omega_N\Big(
           \mathsf P\dot Y-\mathsf P(\dot DX)_j\partial_jY
         +(-1)^{|\mathsf P|}B_{jk}(\partial_j\mathsf P)\partial_kY
         +\tfrac12\mathsf P B_{jk}\partial_j\partial_kY\Big).        \tag{3}
 \end{aligned}
$$
For example the two mixed terms in $B_{jk}\partial_j\partial_k(\mathsf P Y)$ add by antisymmetry. This accounts for the factor one in the third term on the second right side. Transport derivatives in $\dot{\mathsf P}$ remain on the left even when the varied link belongs to the open color transport.

## 3. Leading readings

A homogeneous generating list of $\mathcal N^0$ consists of the profile integration-by-parts relations and the products of a color-covariant polynomial with a derivative of a free equation in that color. Use a basis selected from this list, homogeneous in the pair (factor count, total weight). For each member choose a raw lattice row $\mathcal R_i(f)$ as follows.

* Use symmetrized covariant differences of the projected clovers and centered slots for the remaining polynomial. For a gluino equation take twice the first left row of (3) and for a gauge equation take the second. A derivative of the equation is implemented by the desired centered difference stencil of those rows, placing its transport into $\mathsf P$ before applying (3). Contract the open adjoint indices. For $n$ curvatures and $k$ letters in the classical expression divide by $t_N^n h_N^k$, counting the factor in the equation. Include the summed tests, with differences on the profiles in the units $a_N$.
* For a derivative relation use the exact zero sum of the centered difference on the invariant stencil against $f$ plus the same stencil against the centered difference of $f$. The signs at spin cuts belong to the lifted profile and stencil. The **rooted** terms have readings even though their evaluated sum is zero.

These are admissible raw marks of [Columns](simple_columns.md). The proof in Current section 3 on chains of grouped powers also applies to $K,B$ and to a fixed finite product multiplying the row at its root. A derivative on the gauge weight at a failed small-field test uses the price $\exp(-c\beta_{\rm bare}t_N^2)\le\exp(-c'S_N^2)$, as corrected in Equations Lemma 2. This pays the fixed inverse powers also when multiplying a nonconstant stencil. The cost before choosing the ratio at a given order can be included in $C_{J_N}$. For a separated word use (3) and [Microscopic words (4), (11)](simple_letters.md). The terms on the right each have one kernel spanning the separation, including when the second deletion hits $\mathsf P$. The fixed number of extra terms costs a power of $a_N^{-1}$. Thus
$$
   \omega_N(\mathcal R_i(f))=0,\qquad
   |\omega_N(\mathcal R_i(f)W)|\le C_{W,D_{\rm box},f}
                                          a_N^{-C}e^{-c\delta/a_N}. \tag{4}
$$

The leading linearized readings of these stencils are the chosen generators. Indeed $2D(p)=i\gamma\cdot p+O(|p|^2)$, $E_\nu/t_N$ reads the divergence of the normalized field strength by the Wilson Hessian and centered two-link average, and the stencil derivative reads the ordinary derivative. For the collar keep its nonzero quadratic correction $2\kappa_w/\beta_{\rm bare}$ and use the remaining log expansion of Start. Both the correction and the higher-order terms give $O(t_N)$ at fixed reading order. Matrix multiplication and all higher terms in the projected clover only add curvatures with a factor $t_N$.

At the identity $K$ against a deletion in $\mathsf P$ lowers the number of letters by two with factor $h_N^{-2}$. A derivative of a clover inside $\mathsf P$ can lose that curvature as well as the one in the gauge equation, costing $O(\zeta/t_N^2)=O(S_N^{-2})$. Differentiating a transport has cost $O(\zeta/t_N)$. The trace, one- and two-deletion terms of the second row cost at most this order in the readings, and the two additional slots of $X^TC\dot D X$ cost $O(\zeta h_N^2/t_N)=O(t_N)$ by delay. The higher link derivatives use the same slot factor and a further $t_N$ per extra curvature argument. These estimates are uniform at fixed reading degree, since the grouped-power sums with finitely many derivatives are summable with a fixed positive rate. The tail beyond the common chart costs $O(e^{-c b_N})$.

Order the pairs by decreasing number of factors, then increasing total weight. Read the rows through $w_*$ in the units $a_N$, and solve for the raw top columns $c_i$ by $\mathcal P\mathcal D_N c_i=\mathcal P\mathcal R_i$. The readings just proved have their chosen generator on its own pair and bounded terms in later pairs, up to $O(t_N)$. The raw stencil matrix has the same form with diagonal identity, by the fixed Taylor readings of Columns. In particular these bounds do not require uniform control in $J_N$ of the entire array norm. A finite triangular elimination gives
$$
                  \left\|\sum_i\alpha_i c_i\right\|\ge c|\alpha|   \tag{5}
$$
uniformly in the period and all sufficiently large depths. Here only one independent list is used. In particular no small vector arising from a classically redundant row has been normalized.

## 4. Transport and the equation space

Let $r$ be the common reference. For the summed linear step $\mathcal T_s$ define on each row, using the readings through $w_*$,
$$
 \begin{aligned}
     Q_N&=\mathcal R_i-\mathcal D_N c_i,\\
     z_s&=(\mathcal P\mathcal D_s)^{-1}\mathcal P\mathcal T_s Q_{s+1},
          & Q_s&=\mathcal T_s Q_{s+1}-\mathcal D_s z_s,\\
     w_i&=c_i+\sum_{s=r}^{N-1}\mathcal L_{N,s} z_s .
 \end{aligned}
$$
The first profile units here are $a_s$ since the argument is a descendant of the root, at distance $O(a_s)$. A simple profile monomial at a child transforms as $(L_{s+1}^{-1}y+\delta/L_{s+1})^\gamma$, $|\delta|\le C L_{s+1}$. Thus the proof of Columns (3) for the zero readings still gives $C_j L_{s+1}^{3-w_*}$ on summing children. The inverse on this interval has step cost $C_j L_{s+1}^{w_*-4}$. In particular a summand of the last line costs at most
$$
                  C_{J_N}\prod_{j=s+1}^N C_{J_j}^2/L_j .
$$
Choose ratios as in Current, paying the constants for all weights through that order. The sum is $O(L_N^{-9/10})$, hence (5) also holds for $w_i$ with $c/2$. The array of $\mathcal R_i-\mathcal D_N w_i$ at $s$ is
$$
          Q_s-\mathcal D_s \sum_{r\le j<s}\mathcal L_{s,j} z_j .
$$
By the ordered inverse bound and the same downward gains it costs at most $C_\eta M^\eta R_s^{-(w_*-3)}$. For the sum use the powers
$M_{j,s}^{w_*-4+\eta}M_{j,N}^{-(w_*-3)+\eta}\le
 R_s^{-(w_*-3)+\eta}M_{j,s}^{-1+2\eta}$.
Here $M=M_{0,N}$ and $R_s=M_{s,N}$. The remaining finitely many levels change the constant. Returning to $\rho_s$ profile norm for many labels preserves the upper bounds, and at fixed $r$ the coordinate conversion is constant.

Put
$$
       \mathcal N_{D_{\rm box},N}=
              \mathcal L_{N,r}^{-1}\operatorname{span}\{w_i\}.
$$
For $V$ in this subspace write $\mathcal L_{N,r}V=\sum\alpha_i w_i$. Then
$|\alpha|\le C_\eta M^{w_*-4+\eta}\|V\|$. Define
$$
         R^V=a_r^4\sum_i\alpha_i\mathcal R_i,\qquad
         G^V=a_r^4\sum_i\alpha_i(\mathcal R_i-\mathcal D_N w_i).
$$
The latter has array bound
$$
               |G_s^V|\le C_\eta\|V\| M_{0,s}^{w_*-4+2\eta}
                                                   R_s^{-1/20} .    \tag{6}
$$
This follows by keeping $R_s^{-1+2\eta}$ first. A fixed smaller $\eta$ can always be used. In the two lowest weights in which there are no relations take the zero subspace directly.

For a singleton $A$, denote removal of the sum of its extracted scalars by $A^{\rm ren}$. Write $\mathsf d_V$ for the additional singleton scalar in Positive products (8). By linearity the actual field can be written
$$
               O_N(V;f)=R^V(f)-(G^V(f))^{\rm ren}-s_V(f),           \tag{7}
$$
where $s_V$ is the extracted scalar of $R^V$ minus $\mathsf d_V$. An even row needs this scalar. For any separated spectator (also the empty one) the insertion of $(G^V)^{\rm ren}$ costs $O_{D_{\rm box},W,f}(a_N^{1/20}\|V\|)$ by (6) and the proof of (7) of Normalized Ward equation, with weight $w_*$ instead of $9/2$. With the empty spectator, (4) gives
$-s_V(f)=\omega_N(O_N(V;f))+O(a_N^{1/20}\|V\|)$.
Consequently
$$
 \left|\omega_N(O_N(V;f)W)-\omega_N(O_N(V;f))\,\omega_N(W)\right|
                      \le C_{D_{\rm box},W,f}a_N^{1/20}\|V\| .       \tag{8}
$$

The subspaces $\mathcal N_{D_{\rm box},N}$ have dimension $\dim\mathcal N^0$. Take limits of their orthogonal projections first at fixed period and then with increasing period. Each limit point has the same rank and is contained in $\mathcal N$ by (8), finite-dimensional linearity and the uniform bounds for fixed tests of Positive products. The latter also allow separated spectators with internal coincidences and the admitted observations. By Short distances (7) the dimension cannot be any larger. Thus *every* iterated limit point is $\mathcal N$, independent of the choice of the generating basis. At an interior $q$, (6) of Short distances gives the bound $C\epsilon_q$ on the distance of every unit vector of $I_q^{-1}\mathcal N$ to $\mathcal N^0$. For subspaces of equal finite dimension this is the norm of the difference of the two orthogonal projections, by the singular value decomposition of the projection between them. This proves (1).

It follows also that the labels with the derivative convention of Columns section 4 suffice modulo the identity at separated points. In fact take a complement to the free derivative image at each weight, homogeneous by factor count. By the filtered derivative proof there this is also a complement to the full derivative image. Those complements with profile derivatives span a space $U$ with $U+\mathcal N^0=\mathcal V$, by moving derivatives onto the profile. Surjectivity is open, so $U+I_q^{-1}\mathcal N=\mathcal V$ for large interior $q$. This makes explicit which coordinates at level $q$ suffice. One may equally choose a complement $B$ to $\mathcal N^0$ and use just $I_q B$ for the separated basis.

## 5. Contact formula and the equation sources

Let $V_N\in\mathcal N_{D_{\rm box},N}$ be bounded. Define $\delta^{V_N}_f$ by the right sides of (3), with all profile, difference, transport and normalization factors of $R^{V_N}(f)$ and with zero for the summation-by-parts rows. The rows act also on every transport of the spectator. Use $T_N$ including the final scalar change of Positive products. With $A=T_N(O_1\cdots O_n)(\Phi)$ a physical product, all profiles smooth, and $W$ separated from both $f$ and $\Phi$ as above, one has
$$
 \begin{aligned}
    \omega_N\big(T_N(V_N O_1\cdots O_n)(f\otimes\Phi)W\big)
    ={}&\omega_N\big((\delta_f^{V_N} A)W\big)
           +\omega_N(O_N(V_N;f))\,\omega_N(AW)\\
       &+\sum_{J\ne\varnothing}\pm\omega_N\big(
                 C_N(V_N;O_J)T_N(O_{J^c})(f\otimes\Phi)W\big)
           +O(a_N^{1/20}) .                                        \tag{9}
 \end{aligned}
$$
For each contact the output weight plus test derivative order is at most $w_*+\sum_{i\in J}(\Delta_i-4)$. The contact is zero if the closed supports have empty intersection. At a physical source that depends on links the actual derivative in (3) is required. A discontinuous observation crossing the varied links is outside this statement.

To construct $C_N$ first extract the terms on $V_N\cup J$ already present in the marked exponent, including the translation scalar. The singleton contributes (7). Use (3) on $R^{V_N}$, integrating the unused draws of $W$ first. All deletions hitting $W$ have the same exponential estimate as (4) with a polynomial cost from the other finite-degree words, so only $\delta_f^{V_N} A$ remains to this precision. The scalar of (7) gives the second term by (8) and its proof. Finally add the contact of the recursion in Normalized Ward equation section 4 for $(G^{V_N})^{\rm ren}$ with weight $w_*$. This has a plus sign because that field occurs with a minus in (7). Bound the remainder by (6). The additional scalar exponential on the original labels commutes with this operation. In detail, expand it over subsets $K$ disjoint from the contact set $J$. Its scalar distribution acts on the tests of $K$ only, giving tests for the others uniformly bounded in the required higher norms by Positive products (8). Regroup the terms with fixed $J$ to recover the corrected $T_N$ on $J^c$. The same Koszul convention works in both expansions.

For convergent $V_N$ in the iterated limits, the left side and the disconnected product converge by Positive products, with linear uniformity on bounded coordinate sets. Hence the **combination** of the variation and its prescribed contacts has a limit. Each $V\in\mathcal N$ is obtained this way by the projection argument. In particular the divergence coordinate of the conserved current satisfies (9). No separate convergence of the unsubtracted terms on the right is needed for this conclusion.

In BV language (3) is the one-equation-source operation before the contact change. The second deletion acts on a product by its graded second-order rule even when its factors are different marked polynomials. Formula (9) transports this insertion together with its contacts to the interacting hierarchy in the indicated class. It leaves a genuine further question for several independent equation and antifield sources. Iterating (9) without a new estimate would allow a differentiated spectator to lose its separation and would also differentiate the first set of contacts.
