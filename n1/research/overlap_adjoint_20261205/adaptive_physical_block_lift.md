# A coercive lift on growing physical blocks with additional rows only in rough cells

Issue #305, adjoint overlap C14/C15. Input `9c31e6a2c85e06c1147e337a1ae940f5971ff019`. Li Botao, operator. OpenAI Codex, derivation. Use the original [composed width-three Gaussian block](uv20_exact_blocking.md) at an intermediate width $b=3^j\ge3$ dividing the fine torus side $N$. Its original mean is $b^{-1/2}Q_b$, its scalar contact is $c_b=(1-b^{-1})/2$, and its undivided top coefficient uses
$$
 L_b=D+t_bQ_b^*Q_b,\qquad t_b=(bc_b)^{-1}=2/(b-1).
$$
The argument applies at every admitted gauge field, including massless singular fields. It uses auxiliary rows equal to smaller **original** block averages. Their removal below is an exact finite determinant.

For a cell $A$ of side $a$ sites, inspect the faces with a vertex within graph distance four of any site of $A$. Starting from the prescribed $b$-cells, split $A$ into its $3^4$ nested cells if $a>1$ and one inspected adjoint plaquette chord exceeds $2^{-12}/a^2$. Stop otherwise. For each final cell let $Q_A$ be its transported coisometric mean from the nested physical block, before the physical scalar row factor, and $P_A=Q_A^*Q_A$. At $a=1$ it is the site identity. On this gauge field form the positive additional operator
$$
 J=\sum_{\substack{A\ {\rm final\ cells}\\a<b}}\frac{P_A}{7a^2}.
$$
The inequality deciding each split is gauge invariant. The operator is real in the adjoint colour frames, spin trivial, charge compatible and measurable. Different final cells have disjoint support.

With $E=S_W/4$ the original sum of fundamental Wilson deficits, the following bounds hold with absolute constants:
$$
 \operatorname{Re}(L_b+J)\ge\frac1{28b^2},\qquad
 \operatorname{rank}J\le C b^4 E,\qquad
 \operatorname{Tr}J\le C b^2 E .                                            \tag{1}
$$
Thus under the original running zero-mass vacuum and under the separately normalized complete physical terminal law, the expected number of additional rows divided by the intermediate row count $12(N/b)^4$ is at most $C b^8/\beta$. This tends to zero on intermediate scales $b^8=o(\beta)$. The width $b$ in this conclusion may grow through powers of three.

## Coercivity with the original averaging trees

Use the [localized November Wilson estimate](plaquette_low_mode_count.md) in its form $L\le14D^*D+W$, where $L$ is one half of the covariant gradient squared, and $W(x)$ is thirty times the largest adjoint plaquette chord in the specified four-step neighborhood of $x$. The admitted gauge weight gives $0\le W\le1/2$. Let a nonsingleton final cell have maximum inspected chord $e$. In its axis-ordered frame a forward link in direction $\mu$ differs from identity by at most $3(a-1)e$: move the appended step across at most $3(a-1)$ subsequent steps in the sorted path. The covariant and ordinary internal gradients thus differ on a vector $v_A$ by at most $6ae\|v_A\|$ in the edge counting norm. The actual root-to-site tree path in the composed block is coordinatewise monotone in its cell. Sorting it takes at most $6(a-1)^2$ adjacent interchanges, each inserting one transported plaquette. The normalized mean in this frame differs in operator norm from the constant coisometric mean by at most $6a^2e$. Indeed the entry bound multiplies the site sum with coefficient $a^{-2}$, which is an operator contraction by Cauchy–Schwarz. A flat spin seam can be trivialized within each cell.

The free internal squared-gradient gap above constants is $4\sin^2(\pi/(2a))\ge4/a^2$ by the product Neumann cosine basis. Resolving $v_A$ into its constant part and its orthogonal complement gives
$$
 (1-9a^2 e)\|v_A\|
 \le (a/2)\|\nabla_U v_A\|+\|Q_Av_A\| .
$$
Here $\nabla_U$ uses only internal edges. Since $9a^2e\le9/4096<1/4$, squaring the right side with $(u+v)^2\le2u^2+2v^2$ yields
$$
 \tfrac12\|\nabla_U v_A\|^2+2a^{-2}\|Q_Av_A\|^2
 \ge (9/16)a^{-2}\|v_A\|^2 .
$$
Subtracting $W$ leaves at least $(1/2)a^{-2}\|v_A\|^2$ since $W\le30/(4096a^2)$. On a singleton, $2P_A-W\ge3/2$. Summing and restoring the nonnegative intercell gradient terms gives the stronger local-weight form
$$
 14D^*D+2\sum_{A\ {\rm final\ cells}} a^{-2}P_A
 \ge\tfrac12\sum_{A\ {\rm final\ cells}} a^{-2}\mathbf1_A .
$$
Here $\mathbf1_A$ projects onto all site, colour and spin coordinates of $A$. The overlap circle gives $\operatorname{Re}D=D^*D$. On final width-$b$ cells the original $t_b Q_b^*Q_b$ dominates $P_A/(7b^2)$; on split top cells retain its full positive contribution. Division by fourteen proves the first part of (1).

## Number and total strength of additional rows

At each side $a\ge3$ a failed cell has a face with adjoint chord squared greater than $2^{-24}a^{-4}$. One such face is inspected by at most $4\cdot9^4$ cells in that partition: each must contain a site within distance four of one of its four vertices. Each squared adjoint chord is at most eight times the fundamental deficit. It follows that the number of failed cells of side $a$ is at most $8\cdot 4\cdot9^4\,2^{24} a^4 E$. Each proper final cell is a child of a failed cell. There are at most 81 children, each of rank twelve and with pin coefficient $9/(7a^2)$ at child side $a/3$. Sum the resulting bounds over the geometric scales $a=b,b/3,\ldots,3$ to get (1). The [original energy law](running_energy_law.md) bounds $\mathbb E E\le C N^4/\beta$ under each of the two stated measures. In particular the relative number of extra rows also tends to zero in probability if $b^8=o(\beta)$.

## Local inverse and exact removal of the added rows

For fine site sets at distance $d$, the norm of the associated block of $(L_b+J)^{-1}$ is at most
$$
 56b^2\exp[-2^{-22}d/b^2] .                                                 \tag{2}
$$
In fact conjugate by multiplication by $e^{\alpha f}$, $\alpha=2^{-22}/b^2$, for $f$ of graph Lipschitz constant one. The [weighted Wilson contour calculation](first_lift_spin_structure.md) bounds the change of $D$ by $1400(e^\alpha-1)$. Each $P_A$ has row and column sums of block norms one and range at most $4a$, so its conjugation change is at most $e^{4a\alpha}-1$. Use disjointness for $J$ and the same estimate for the top projections. The total change has norm bounded by
$$
 2800\alpha+ t_b\,8b\alpha
      +\max_{a\ge1} 8a\alpha/(7a^2)
 \le (2800+24+8/7)\alpha <1/(56b^2).
$$
We used $e^u-1\le2u$ in the indicated range. The inverse series about (1) and the distance-to-input weight prove (2).

Stack the additional means $Q_A/(\sqrt7 a)$ into the row map $K$, so $K^*K=J$. The original density uses exactly
$$
 |\operatorname{Pf}(C L_b)|
 =\operatorname{Pf}(C[L_b+J])\,
   |\det(1-K(L_b+J)^{-1}K^*)|^{1/2}.                                     \tag{3}
$$
The augmented Pfaffian is strictly positive by the positive-mass orientation: start at positive fine mass, turn on $t_bQ_b^*Q_b+J$, and then decrease the mass to zero; strict accretivity for positive mass and (1) at zero exclude crossings. This argument keeps the rows fixed at the given field. The matrix determinant lemma proves (3), also for singular $L_b$. The factor $c_b^{r_b/2}$ with $r_b=12(N/b)^4$ multiplies both sides for the full original top coefficient. The matrix in its correction determinant is a contraction: for $x=(L_b+J)^{-1}K^*y$ one has $\operatorname{Re}\langle y,Kx\rangle\ge\|Kx\|^2$ by accretivity of $L_b$. Expanding $\|y-2Kx\|^2$ gives at most $\|y\|^2$, and averaging with the identity proves the claim. Consequently its determinant modulus is at most one. Its rank-sized determinant is over exactly the additional rows counted in (1).

The ordinary massless vacuum admits the identical deletion formula with the same strictly positive augmented Pfaffian and with $K$ enlarged by the original rows $\sqrt{t_b}Q_b$; the contraction argument now uses $\operatorname{Re}D\ge0$. This places both original scalar densities over one local invertible matrix. Their two remaining determinants, of sizes $\operatorname{rank}J$ and $r_b+\operatorname{rank}J$, retain all possible zeros. Controlling their integrated ratio through subsequent scales remains open.

## Complete retained Grassmann polynomial

The same rows give the complete original output at fixed fine gauge field. Integrate auxiliary Grassmann coordinates $y$, twelve per proper final cell, with the translated identity kernel
$$
 \frac{1}{\operatorname{Pf}(C_y)}
 \exp\!\left[\tfrac12(y-K\lambda)^T C_y(y-K\lambda)\right],
$$
where $C_y$ is the direct sum of the original site charge forms. Its Berezin integral is exactly one; $\operatorname{Pf}(C_y)=(-1)^{\#\{\rm proper\ final\ cells\}}$ in site order. The sign is retained even if there is an odd number of auxiliary sites. Multiply this identity by the original composed kernel $K_b(\chi_b,\lambda)$, with its normalization $c_b^{r_b/2}$. Stack $\sqrt{t_b}Q_b$ above $K$ to form $F$ and stack the arguments $c_b^{-1/2}\chi_b$ above $y$ to form $z$. With $C_z$ the direct sum charge form, the two exponents and the fine action together are
$$
 \tfrac12\lambda^T CD\lambda+\tfrac12(z-F\lambda)^TC_z(z-F\lambda).
$$
Here $F^*F=t_bQ_b^*Q_b+J$, the averaging maps are real, and $C_zF=FC$. Completing the fine square, the original output polynomial in $\chi_b$ is exactly
$$
 \frac{c_b^{r_b/2}\operatorname{Pf}(C[L_b+J])}{\operatorname{Pf}(C_y)}
 \int dy\,\exp\!\left[
  \tfrac12 z^TC_z(1-F(L_b+J)^{-1}F^*)z\right] .
$$
All swaps of full site blocks have even parity. This expression is valid at zeros of either original Pfaffian. The matrix $1-F(L_b+J)^{-1}F^*$ is a contraction by the deletion argument with $D$. A degree-$2k$ coordinate coefficient after integration uses the principal skew minor on the selected $2k$ original rows and **all** auxiliary rows. Its modulus is consequently at most $c_b^{r_b/2-k}\operatorname{Pf}(C[L_b+J])$ by the Pfaffian square and the contraction bound. This includes every contact of the composed physical mean. At fixed field (2) applies to the underlying fine inverse. Field derivatives across a change of partition and bounds in original vacuum units require further estimates.
