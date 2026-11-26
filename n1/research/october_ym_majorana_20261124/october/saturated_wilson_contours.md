# Adjoint Wilson loops as exact Majorana source coefficients

Use the site's four spin and three adjoint color coordinates, Wilson parameter one, periodic gauge links, and the antiperiodic temporal spin seam. The normalized Berezin integral at fixed gauge field is $\operatorname{Pf}(CD_W(m))/\operatorname{Pf}(C)$. Introduce the ordinary independent scalar site-mass sources $t_x$ by replacing the diagonal $4+m$ with $4+m+t_x$. The coefficient $[t_x^k]$ inserts the $k$th term of the local mass exponential, including its original factorial. At each site the sixth coefficient saturates its twelve Grassmann variables. [Wilson–Majorana action and Berezin orientation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/b43e1d592b5721c401579274741b8564e5778a1b/n1/research/stage30_20261124/wilson/axial_mass/thermal_mass_endpoint.md)

On a torus of side $n\ge4$, let $C_0$ be an elementary face boundary, a contractible axis-aligned rectangular perimeter whose vertices induce exactly its cycle in the nearest-neighbor graph, or a full straight coordinate line winding once. A $1\times2$ rectangle, for example, has an extra edge joining the midpoints of its long sides. Write $L$ for its number of vertices, $U_{C_0}$ for the ordered fundamental holonomy and $W=\operatorname{Ad}(U_{C_0})\in SO(3)$. Extract the sixth source coefficient at every exterior site, leaving all contour sources free. The resulting polynomial is exactly

$$
\boxed{\det{}_3(Q I+cW)^2},\qquad
Q=\prod_{x\in C_0}(4+m+t_x),\qquad
c=\begin{cases}
1/4 & \text{rectangular perimeter, including one face},\\
-1 & \text{periodic spatial line},\\
+1 & \text{antiperiodic temporal line}.
\end{cases}                                                     \tag{1}
$$

The formula holds for every compact field and every real $m$. Let $[\prod t_x^{k_x}]$ denote coefficient extraction in the full normalized Gaussian. Since the top coefficient $[\prod_x t_x^6]$ equals one, (1) gives the following identity of fixed-field Berezin integrals at the original mass:

$$
\boxed{
\left(
\left[\prod_{x\notin C_0}t_x^6\prod_{x\in C_0}t_x^5\right]
-[6(4+m)]^L\left[\prod_x t_x^6\right]
\right)
\frac{\operatorname{Pf}(C(D_W(m)+\operatorname{diag}(t_x)))}{\operatorname{Pf}(C)}
=2c\operatorname{tr}_{\rm ad} U_{C_0}.}                       \tag{2}
$$

Indeed $\det{}_3(QI+cW)=Q^3+c\operatorname{tr}(W)Q^2+c^2\operatorname{tr}(W)Q+c^3$. Only $Q^6$ and $Q^5$ in its square contribute to the marked fifth coefficients. They give $[6(4+m)]^L$ and $2c\operatorname{tr}(W)$, respectively. Thus the centered insertion has no link-dependent coefficient. For several contours with disjoint vertex sets and no intervening nearest-neighbor edge, exterior saturation leaves a block diagonal matrix. Taking the fifth coefficient on each contour minus its indicated multiple of the sixth coefficient gives the product of the right sides of (2). A common bounded gauge spectator may multiply each identity. If one evaluates the insertion in the full mass-$m$ expectation with nonzero partition, division by the full expectation of the completely saturated insertion cancels the same partition and gives the ordinary normalized Wilson expectation of (2).

The fourth coefficient also recovers the spin-two character $\chi_2$. Write $K_j=[\prod_{x\in C_0}t_x^j]\det{}_3(QI+cW)^2$, $d=4+m$, and $\chi_1=\operatorname{tr}W$. Since $1+\chi_1+\chi_2=\chi_1^2$, the $Q^4$ term of (1) gives

$$
K_4-(15d^2)^L-(5d)^L\bigl(K_5-(6d)^L\bigr)
=c^2(\chi_1^2+2\chi_1)=c^2(1+3\chi_1+\chi_2).
$$

Every coefficient in (1) has degree at most two in $\chi_1$. The gauge functions obtained by linear combinations of a single contour's scalar source coefficients are therefore exactly the span of $1,\chi_1,\chi_2$.

**Cycle calculation.** Exterior saturation leaves the four-component spin and three-component color Wilson matrix on the induced cycle, in the normalized orientation on those sites. Charge conjugation acts sitewise and moving two complete twelve-component blocks past one another has positive sign. Temporarily suppose $d_x=4+m+t_x\ne0$ on the cycle and put $K=\operatorname{diag}(d_x)^{-1}$ times the restricted Wilson hopping matrix, so that the restricted Dirac operator is $\operatorname{diag}(d_x)(I-K)$. Every cyclic trace word with an immediate reversal contains $P_\mu^+ P_\mu^-=0$, where $P_\mu^\pm=(I\pm\gamma_\mu)/2$. A closed word contributing to the trace must wind around the induced cycle $j\ge1$ times in a fixed orientation. It has $L$ choices of its first vertex, color transport $W^{\pm j}$ and diagonal factor $Q^{-j}$.

For a rectangle $P_\mu^\pm P_\mu^\pm=P_\mu^\pm$ collapses each straight side. On the two used directions the spin representation is two copies of the two-dimensional Clifford representation. In one copy set $\gamma_1=\mathrm{diag}(1,-1)$ and $\gamma_2=\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)$. Multiplication gives

$$
P_1^-P_2^-P_1^+P_2^+=\frac14\begin{pmatrix}0&0\\-1&-1\end{pmatrix}.
$$

Its $j$th power has trace $(-1/4)^j$. The reverse word has the same trace by transposition and simultaneous reversal of the two projection signs, implemented by conjugation by the product of the two gamma matrices. The spin seam is flat on each contractible rectangle. On a winding straight line the full spin trace is two in either direction, with an additional seam factor $(-1)^j$ precisely on a thermal line. With $c$ from (1) this yields

$$
\operatorname{tr}K^{Lj}=2L\left(\frac{-c}{Q}\right)^j
  \bigl(\operatorname{tr} W^j+\operatorname{tr}W^{-j}\bigr),
\qquad \operatorname{tr}K^k=0\quad(L\nmid k).
$$

Expanding $\log\det(I-zK)$ at $z=0$ gives

$$
\det(I-zK)=\det{}_3(I+cz^L W/Q)^2\det{}_3(I+cz^L W^{-1}/Q)^2.
$$

This polynomial identity holds for every $z$. The two determinants coincide because $W^{-1}=W^T$. At $z=1$, restoring $\det\operatorname{diag}(d_x)=Q^{12}$ gives the fourth power of $\det{}_3(QI+cW)$. The normalized Pfaffian and $\det{}_3(QI+cW)^2$ are polynomials with the same square and the same leading monomial $\prod_x d_x^6$. This proves (1), including vanishing $d_x$. At $m=-3$, setting all contour sources to zero gives zero for every spatial winding line and $4(\operatorname{tr}_{\bf2} U_{C_0})^4$ for every thermal line, since $1+\operatorname{tr}_{\rm ad}U=(\operatorname{tr}_{\bf2}U)^2$.

**One face on the funded Wilson family.** With zero face sources set $q=(4+m)^4$, $A=q+1/4$ and $y=1-(\operatorname{tr}_{\bf2}U_{C_0}/2)^2$. Denote the exterior-saturated coefficient by $M$. The $SO(3)$ character $\operatorname{tr}W=3-4y$ gives

$$
M=A^2(A^2-qy)^2,\qquad
A^2(q-1/4)^4\le M\le A^6,\qquad
A^6-M=2qA^4y-q^2 A^2 y^2.                                       \tag{3}
$$

The endpoints occur at fundamental trace zero and at central fundamental holonomy respectively. In particular $M=4^{-6}$ at $m=-4$ on the whole integration domain. The only zeros of $M$ have $q=1/4$ and $\operatorname{tr}_{\bf2}U_{C_0}=0$.

On the funded SU(2) fine Wilson sequence let $\beta$ be the coefficient of the normalized fundamental trace defect and $\mathbb E_\beta$ its probability expectation. The repository’s elementary-curvature calculation for this October Wilson sequence gives $\beta\mathbb E_\beta(1-\operatorname{tr}_{\bf2}U_{C_0}/2)\to3/4$, while the three quaternion-vector components scaled by $\sqrt\beta$ converge in distribution to independent centered Gaussians of variance $1/2$. The squared vector length is exactly $y$. The trace defect tends to zero in probability, so $2\beta(1-\operatorname{tr}_{\bf2}U_{C_0}/2)$ converges in distribution to one half the sum of squares of three independent standard real Gaussians. Its mean tends to $3/2$, the mean of that limit. These nonnegative variables are therefore uniformly integrable. They dominate $\beta y$, and $0\le y\le1$ tends to zero in probability. Consequently $\beta\mathbb E_\beta y\to3/2$ and $\beta\mathbb E_\beta y^2\to0$. Writing $\chi^2_3$ for the sum of the three standard Gaussian squares, (3) now gives

$$
\lim_{\beta\to\infty}\beta(A^6-\mathbb E_\beta M)=3qA^4,
\qquad \beta(A^6-M)\ \xrightarrow{\rm law}\ qA^4\chi^2_3,
\qquad \lim_{\beta\to\infty}\beta(3-\mathbb E_\beta\operatorname{tr}W)=6.
$$

For $r\ge1$ fixed, disjoint elementary faces with no connecting edge may be selected at cutoff-dependent positions. Replacing $A^{6r}$ by the product of their coefficients changes the mean at first order by $3rqA^{6r-2}/\beta$, in the precise sense that $\beta(A^{6r}-\mathbb E_\beta\prod_{i=1}^{r} M_i)\to3rqA^{6r-2}$. Indeed the common one-face marginal and $\beta\mathbb E y^2\to0$ make all cross terms vanish after multiplication by $\beta$, by Cauchy–Schwarz and boundedness. These expectations divide the source numerator by the ordinary Wilson partition. [Funded finite-measure identification](OctoberSU2.lean) · [Selected elementary curvature and mean](selected_lattice_curvature.md) · [Exact rational Pfaffian replay](check_saturated_face_minor.py)
