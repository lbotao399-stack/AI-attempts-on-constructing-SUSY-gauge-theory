# Three physical masses on the same retained block coordinates

Issue #305, C14, thermal adjoint overlap. Input main `44e3d4238f76eaecacc2a88a260656ce64898617`. Li Botao (operator), OpenAI Codex (derivation). Use the core projector $P$, its complement $F$, the volume $V=N^4$ and the gap $ch$ of the [sampling theorem](block_local_soft_space.md), where $h=\beta^{-1/2}$. The original half overlap $D$ gives the positive contraction $H=D^*D$. Compress its form to the complement by $A=FHF|_F\ge ch$ and put $B=FHP|_P$, a map from retained to eliminated coordinates. Empty determinants are one.

### Alternating form bounds without a small-eigenvalue denominator

At positive squared mass $s<1$ the original squared operator is $(1-s)H+s1$. Set $\lambda=s/(1-s)$. Let $S_\lambda$ be the Schur complement of $A+\lambda$ in $H+\lambda$ on the retained coordinates. It satisfies the exact identity
$$
 S_\lambda=S_0+\lambda\big[1+B^* A^{-1}(A+\lambda)^{-1}B\big].
 \tag{1}
$$
In particular $S_0\ge0$ and $S_\lambda\ge\lambda$. Take the quadratic and cubic truncations in $\lambda$ on this *same space*:
$$
 K_2(\lambda)=S_0+\lambda(1+B^*A^{-2}B)-\lambda^2 B^*A^{-3}B,\qquad
 K_3(\lambda)=K_2(\lambda)+\lambda^3 B^*A^{-4}B .
$$
Scalar division of the resolvent in (1) gives
$$
 S_\lambda-K_2(\lambda)=\lambda^3 B^*A^{-3}(A+\lambda)^{-1}B,\qquad
 K_3(\lambda)-S_\lambda=\lambda^4 B^*A^{-4}(A+\lambda)^{-1}B .
$$
For each remainder divide its integrand in the spectral calculus of $A$ by $\lambda A^{-1}(A+\lambda)^{-1}$. Since $A\ge ch$, (1) gives the form inequalities
$$
 [1-(\lambda/(ch))^2]S_\lambda\le K_2(\lambda)\le S_\lambda
 \le K_3(\lambda)\le[1+(\lambda/(ch))^3]S_\lambda .
 \tag{2}
$$
They hold across massless zero sectors. Only positive-mass matrices will enter determinant ratios.

### The same-field comparison in the original gauge integral

Use the [physical Pfaffian mass law](spectral_mass.md) and its [compensated positive product](compensated_physical_mass.md), with $x=N^{-2}$, levels $s=jx$, $j=1,2,3$, and original exponents $d_1=3,d_2=-3,d_3=1$. At each field its value is
$$
 G_3(U)=\prod_{\substack{j=1,2,3\\\rm mass\ levels}}
   \det[(1-jx)H+jx]^{d_j/4} .
$$
For degree $k=2,3$ define the comparison expression on the $q=\operatorname{rank}P$ retained coordinates by
$$
 \det(A)^{1/4}
 \prod_{\substack{j=1,2,3\\\rm mass\ levels}}
 \det\!\left[(1-jx)K_k\!\left({jx\over1-jx}\right)\right]^{d_j/4}.
 \tag{3}
$$
At mass zero the separate Schur identity gives $\det(A)^{1/4}\det(S_0)^{1/4}=p_0$, including a zero retained determinant. For $x>0$ the level $j$ in (3) contributes the scalar $(1-jx)^{q d_j/4}$ because $\det[(1-jx)K]=(1-jx)^q\det K$. The corresponding exact hard determinant before compensation is $\det[(1-jx)A+jx]$, with its full hard dimension.

For an eigenvalue $u\ge ch$ of $A$, the log of the compensated scalar divided by $u$ lies between zero and $2[x(1-u)/u]^3$ by the [mass integral](compensated_physical_mass.md). Taking the physical fourth root and summing gives a hard log error at most $\tfrac12 x^3\operatorname{Tr}_F A^{-3}$. On all fields this is at most $6V(x/(ch))^3$. There is a sharper bound on $\beta E\le A_{\rm shell}V$, with $A_{\rm shell}$ any fixed shell constant. By min–max compression and the [plaquette count](plaquette_low_mode_count.md), the number of eigenvalues of $A$ below or equal to $u$ is at most $C(Vu^2+E+1)$ for $0\le u\le1$. Here the original count takes singular threshold $\sqrt u$, and $(N^{-2})^2V=1$. Integrating the counting function from $ch$ to one gives
$$
 \operatorname{Tr}_F A^{-3}
 \le12V+3C\int_{ch}^1 (Vu^2+E+1)u^{-4}\,du
 \le C_{A_{\rm shell}}V\sqrt\beta .
 \tag{4}
$$
The identity used for each eigenvalue is $u^{-3}=1+\int_u^1 3v^{-4}\,dv$. Thus the total hard log cost on the shell is bounded by $C_{A_{\rm shell}}\sqrt\beta/N^2$.

For sufficiently large $N$, $3x/(1-3x)\le6x\le ch/2$. By (2), taking eigenvalue products and multiplying by $|d_j|/4$ bounds the sum of retained log errors by $Cq(x/(ch))^k$ for the degree $k$ expression. With $q\le C_{A_{\rm shell}}V/\beta$, the absolute log of the ratio of (3) to $G_3(U)$ therefore obeys
$$
 \begin{array}{ll}
 C_{A_{\rm shell}} & (k=2),\\[2pt]
 C_{A_{\rm shell}}\sqrt\beta/N^2 & (k=3).
 \end{array}
 \tag{5}
$$
In particular the cubic has vanishing total log error uniformly over the entire shell, regardless of the number of zero modes. Gauge dependence enters through the original links and the same finite collection of mass-independent coefficients in (3). Their computation uses solves on $F$. The variables supporting the matrices belong to the disjoint cores.

Write $d\mu_\beta$ for the original gauge weight and $Z_0=\int p_0\,d\mu_\beta$. The [sharp scalar bound](compensated_mass_sharp_constants.md) gives $0<G_3(U)\le1$. The [original bare gauge tail](massless_source_action_range.md) therefore bounds the integral of $G_3$ outside a sufficiently large action shell by $e^{-2V}Z_0$. Inside the shell, integration preserves both inequalities (5). Consequently boundedness of $\int G_3\,d\mu_\beta/Z_0$ is equivalent to boundedness of the shell integral of (3) in the same units, for either degree. For the cubic, the two shell integrals have ratio tending to one. The positive denominator over *all* fields is exactly $\int\det(A)^{1/4}\det(S_0)^{1/4}\,d\mu_\beta$. A bound for either retained integral would dominate the full terminal source by the [original pointwise comparison](compensated_mass_sharp_constants.md). That integrated bound is open.

An independent [variational construction](block_local_compensated_review.md) instead realizes all three homogeneous masses on one positive compression of dimension at most $3q$. The oriented Dirac operator that carries the actual unamputated source words is constructed in the [chiral elimination proof](local_retained_schur.md).

Signed by OpenAI Codex.
