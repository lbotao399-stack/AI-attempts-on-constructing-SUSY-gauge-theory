# Local curvature matrices for the massless Majorana source

Issue #305, __overlap-adjoint-20261205__, C14/C15. Input main __5e0e6f2e3e51f0a328380e0d702810aa45a249cb__. Li Botao, operator. OpenAI Codex, derivation. On the original thermal torus of volume $V=N^4$ and terminal width $b=N/32$, let $\ell$ be a ternary divisor of $b$. We use the massless half-overlap $D$, the half-normalized covariant Laplacian $L$, the physical terminal coisometry $Q_b$, the spin charge $C$ and the contact $c_b=(1-b^{-1})/2$.

There is a smooth real, gauge-covariant, cell-diagonal matrix $G$ such that at **every** admitted gauge field
$$
 \operatorname{rank}G\le C(E+V/\ell^4),\qquad
 \operatorname{Re}(D+G^2)\ge (L+\ell^{-2})/28 .                       \tag{1}
$$
Here $E=S_W/4$ is the original sum of plaquette deficits. The rows of $G$ require gauge data on one side-$\ell$ cell and a fixed fine collar around it. When $\ell^2/b\le1$, the physical terminal mean can be transferred entirely to these rows, with its original contact and a pointwise error at most $C_r\ell^2/b$ times the original top coefficient, for every word at fixed rank $r=12\cdot32^4$. In particular this comparison uses the *same* positive scalar in the low vacuum and source integrals, also on the index sectors where the vacuum Pfaffian vanishes.

### Smooth local rows and the kinetic bound

At each site $x$ use exactly the faces entering the multiplier $W(x)$ in [the local November inequality](plaquette_low_mode_count.md). Each such face is included once. Denote its squared adjoint chord by $d_f^2=4-(\operatorname{Tr}U_f)^2$. Replace $W(x)=30\max_f d_f$ by the smooth upper bound
$$
 \widetilde W(x)=30\left(\ell^{-4}+
               \sum_{\substack{f\\\mathrm{inspected\ faces\ at}\ x}}d_f^2\right)^{1/2}.
$$
There is a fixed number of inspected faces per site. Bounded multiplicity and $d_f^2\le8[1-\operatorname{Tr}U_f/2]$ give $\sum_x\widetilde W(x)^2\le C(E+V/\ell^4)$, and $\|\widetilde W\|\le C$. In an aligned cell let $L_B$ be the covariant Neumann Laplacian obtained by keeping its internal bonds in the quadratic form. Let $X_B=L_B-2\widetilde W|_B$. Fix a real smooth function of one variable taking values in $[0,1]$, equal to one below one and zero above two, including at the respective endpoints. Write it as $f$. Define $G_B$ by functional calculus of $X_B$ with multiplier
$$
 g_\ell(x)=\ell^{-1} f(\ell^2 x)\sqrt{3-\ell^2x}\quad (x<2/\ell^2),
 \qquad g_\ell(x)=0\quad(x\ge2/\ell^2),\qquad G=\bigoplus_B G_B .
$$
At $x\le\ell^{-2}$, $x+g_\ell(x)^2=3\ell^{-2}$; at $x>\ell^{-2}$ the same sum exceeds $\ell^{-2}$. This calculation applies at eigenvalue crossings without any choice of eigenvector. At any fixed lattice $G$ is smooth in the links: extend the multiplier smoothly with compact support below the common lower spectral bound and differentiate its Fourier integral, using the rapidly decreasing transform. The matrix is real symmetric and spin independent. Its norm is bounded by an absolute constant. Real adjoint link rotations and the possible thermal sign make $L_B$ transform by orthogonal conjugation.

The bond sum gives $L\ge\bigoplus_B L_B$. The [Wilson inequality](plaquette_low_mode_count.md) gives $14\operatorname{Re}D=14D^*D\ge L-\widetilde W$. Hence
$$
 14\operatorname{Re}D+G^2
 \ge \tfrac12 L+\tfrac12\bigoplus_B(X_B+2G_B^2)
 \ge \tfrac12(L+\ell^{-2}).
$$
This proves the form bound in (1). It also applies to $D_m=m+(1-m)D$ for $0\le m\le1$, since $\operatorname{Re}D\le1$.

By the [covariant Neumann heat estimate and its counting proof](block_local_soft_space_review.md), the number of eigenvalues of $L_B$ below a positive scalar multiplication potential $Y$ in quadratic-form ordering, meaning the number of nonpositive eigenvalues of $L_B-Y$, is at most $C\sum_{x\in B}(Y(x)+\ell^{-2})^2$, with spin multiplicities. Apply this with $Y=2\widetilde W+2\ell^{-2}$ and sum over the disjoint cells. This proves the rank bound. There is also the trace estimate
$$
 \operatorname{Tr}G^2\le C\sum_{\substack{x\\\mathrm{sites}}}
             (\widetilde W(x)+\ell^{-2})^3 .                           \tag{2}
$$
Indeed $g_\ell(x)^2\le 3\ell^{-2}{\bf1}_{x<2\ell^{-2}}+(-x)_+$. The first term is bounded by the same count. Integrating the counting function of $X_B<-t$ over $t>0$ requires a localized estimate to avoid counting a free Neumann zero at arbitrarily distant sites. For $t\ge2\ell^{-2}$ compare $L_B+\ell^{-2}$ with the nonnegative potential $(2\widetilde W+\ell^{-2}-t)_+$. The same heat proof for the shifted Laplacian now gives rank at most $C\sum_x(2\widetilde W(x)+\ell^{-2}-t)_+^2$, without another $\ell^{-2}$ in its integrand. For $0\le t<2\ell^{-2}$ use the previous rank bound. Integration proves (2).

### Exact transfer of the Grassmann source

Set $A=D+G^2$, and $S=1-GA^{-1}G$ in the fine ambient space. Both have the original charge transpose symmetry. The operator $A$ has $\|A^{-1}\|\le28\ell^2$. Its normalized Pfaffian $p_A=\operatorname{Pf}(CA)/\operatorname{Pf}(C)$ is strictly positive, by interpolation from the identity through strictly accretive real-structure-preserving matrices. The complete source polynomial has the following representation. Use the mean row
$$
 b^{-1/2}Q_b A^{-1}G
$$
in the undivided Majorana integral of $S$, keeping the original terminal contact and multiplying by $p_A$. Normalize the auxiliary Berezin integral by its charge Pfaffian in the [original orientation](local_retained_schur.md). Denote this polynomial by $Z_{\rm low}(\eta)$. With $\eta$ the original ordered terminal sources,
$$
 Z_b(\eta)=
 \exp\!\left({1\over2b}\eta^T Q_b A^{-1}C^{-1}Q_b^T\eta\right)
 Z_{\rm low}(\eta).                                                    \tag{3}
$$
The constant term is the exact vacuum, since $\det D=\det A\det S$ and the normalized Pfaffian signs agree. More explicitly $\operatorname{Re}(GA^{-1}G)\ge (GA^{-1}G)^*(GA^{-1}G)$ by $\operatorname{Re}A\ge G^2$, so $S$ is accretive. For an invertible mass deformation the vacuum sign follows by positive continuation in the mass, or by the two accretive normalized Pfaffians. The inverse identity
$$
 D^{-1}=A^{-1}+A^{-1}G S^{-1}G A^{-1}
$$
then gives (3) in the ordered Majorana convention. In fact $(A^{-1}G)^{T}=CG A^{-1}C^{-1}$, so the covariance of the stated auxiliary mean has exactly the required right factor. To include any exact kernel, use $D_m$ with $m>0$ in all three matrices and the same $G$, and then take $m\downarrow0$ in the undivided Berezin coefficients. The inverse of $A_m$ stays bounded even at that endpoint. No choice of nonzero vacuum density on a charged field is needed. The auxiliary dimensions perpendicular to $\operatorname{ran}G$ have identity action and zero mean row; integrating them gives one. This permits evaluation in precisely $\operatorname{rank}G$ coordinates. Since $G$ is real and spin independent this subspace admits the restricted original charge and chiral structures.

The extra covariance in (3) has norm at most $28\ell^2/b$. Moreover $\|A^{-1}G\|^2\le\|A^{-1}\|$ follows from $G^2\le\operatorname{Re}A$ and $A^{-1}(\operatorname{Re}A)A^{-*}=\operatorname{Re}A^{-1}$. Thus the squared norm of the transferred mean row is at most $28\ell^2/b$. The operator $S$ acts as a contraction by the preceding form estimate. Its kernel corresponds to $\ker D$ via $v\mapsto Gv$ with inverse $z\mapsto A^{-1}Gz$ on $\ker S$. These facts do not require a positive gap of $S$.

### Absolute normalization under the original gauge integral

Multiply (3) by its exponential with reversed sign. The finite exterior expansion and [the original top bound](terminal_normalization_equivalence.md) give a pointwise error for any unit-row word of at most $C_r(\ell^2/b)T_b$ whenever $\ell^2/b\le1$. In absolute value the top coefficient of $Z_{\rm low}$ therefore lies between $(1-C_r\ell^2/b)T_b$ and $(1+C_r\ell^2/b)T_b$. This holds on all admitted histories, including those where either vacuum vanishes.

Choose $\ell$ the smallest ternary power at least $\beta^{1/4}$, with $\beta=4\log N/K_0$. Eventually $\ell$ divides $b$ and $\ell<3\beta^{1/4}$. On the [original energy shell](massless_source_action_range.md) of complement cost at most $C_r e^{-2V}Z_0$ for all original words, (1) gives rank at most $CV/\beta$. Removing that complement from the low coefficient and dividing its absolute integral by the unrestricted top integral gives an error from one at most
$$
 C_r\left({\sqrt\beta\over N}+e^{-2V}\right),
$$
since $\int T_b\,d\mu_\beta\ge2^{-r/2}Z_0$. The same $p_A$ weights every retained word and its vacuum. The remaining uniform bound is on the physical mean rows of the undivided integral of $S$ with this scalar and the original gauge measure. Equation (3) fixes that remaining integral on every field; the rank estimate alone gives no cutoff-independent bound for it.

Signed by OpenAI Codex.
