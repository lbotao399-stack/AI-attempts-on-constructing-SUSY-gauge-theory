# A local row bound for the original terminal integral on its energy shell

Issue #305, adjoint overlap C14/C15. Li Botao, operator. OpenAI Codex, derivation. Input `aef0a88ea57a9a90a107a5285b9737bac503d039`. For the original regulator on $V=N^4$ sites, choose an intermediate ternary width $b$ dividing $N/32$. Keep the complete original physical rows $\sqrt{t_b}Q_b$ of the [terminal reduction](adaptive_original_terminal_ratio.md). A choice of auxiliary modes supported separately in each $b$-cell gives
$$
 \#\{\mathrm{original\ and\ auxiliary\ rows}\}
 \le C(V/b^4+E),\qquad E=S_W/4 .                                        \tag{1}
$$
For $\beta^{1/4}\le b<N/32$ the fields whose row count exceeds $C_0 V/\beta$ contribute at most $e^{-cV}$ in original massless vacuum units, both for the vacuum and the complete physical terminal source. The reduced determinant ratio on the other fields is equivalent to the original normalization problem. It retains the exact physical source hierarchy, chiral zero modes and mass response. A common positive scalar has an analytic version with multiplicative real evaluation error tending to one uniformly.

## Coercivity by cell-supported real modes

Write $s=b^{-2}$. At a fine site $x$ use the same inspected faces as the [November local Wilson comparison](plaquette_low_mode_count.md), namely those with a vertex within four steps of $x$. For a face with fundamental transport $U_f$, put $d_f^2=4-(\operatorname{Tr}U_f)^2$. Define the scalar potential
$$
 M(x)=\left(s^2+900\sum_{f\ {\rm inspected\ at}\ x}d_f^2\right)^{1/2}.
$$
This dominates $W(x)=30\max_f d_f$ from that comparison. It has an absolute upper bound by finite incidence, uniformly in $b,N$. Also
$$
 \sum_{x\ {\rm sites}}M(x)^2\le V s^2+C E
$$
since each squared chord is at most eight times the fundamental deficit and each face is inspected at most $4\cdot9^4$ times. Let $L_C$ denote one half of the internal covariant gradient squared on a $b$-cell $C$, with the free endpoints of the internal graph (Neumann form). It acts on real colour and site coordinates, identically on spin. The local form bound and the positive crossing-bond terms yield
$$
 14\operatorname{Re}D=14D^*D\ge
  \bigoplus_{C\ {\rm cells}} (L_C-M|_C).
$$
For the real symmetric cell matrix $B_C=s-L_C+M|_C$, adding its positive part divided by fourteen in each cell gives an operator with
$$
 \operatorname{Re}\left(D+t_b Q_b^*Q_b+
       \tfrac1{14}\bigoplus_{C\ {\rm cells}}(B_C)_+\right)\ge s/14 .
                                                                         \tag{2}
$$
Any positive cell pin dominating $(B_C)_+/14$ has the same bound. We use pins supported on the spectral subspace $B_C>-s$ for the sparse evaluation below.

## Number of local modes

On each $C$, the real covariant heat semigroup for $L_C$ is bounded on its diagonal, in site block trace, by twelve times the scalar Neumann heat kernel. To see this expand $e^{-tL_C}=e^{-4t}\exp[t(4-L_C)]$. At a site of internal degree $q$, the diagonal of $4-L_C$ is the nonnegative holding weight $4-q/2$. Each neighbor block is one half of an orthogonal parallel transport. Each return path is therefore bounded by its scalar weight including boundary holdings. For one axis the normalized Neumann cosine eigenfunctions have squared values at most $2/b$ (the constant has squared value $1/b$), and $1-\cos(\pi j/b)\ge2j^2/b^2$. Bounding the decreasing positive sum by its integral gives the diagonal estimate $b^{-1}+\sqrt{\pi/(2t)}$. Taking four products and multiplying by $e^{-s t}$ gives
$$
 \operatorname{tr}_{\rm site} e^{-t(L_C+s)}(x,x)\le C t^{-2}\quad(t>0).
$$
Here the site trace includes the four spins and three colours. Indeed $(\sqrt{st}+\sqrt{\pi/2})^4 e^{-st}$ is bounded on $[0,\infty)$.

An eigenvalue $B_C>-s$ is an eigenvalue $L_C-M|_C<2s$. The Birman–Schwinger count for this latter inequality uses the positive reference $L_C+s$ and potential $B=M|_C+3s$. For clarity write $Tf(t)=e^{-t(L_C+s)/2}B^{1/2}f$, in the Hilbert space integrated over $0<t<\infty$. Then $T^*T=B^{1/2}(L_C+s)^{-1}B^{1/2}$ and the desired count is at most the number of its eigenvalues at least one by congruence and singular-value equality. Split $T$ using input site cutoffs $tB(x)\le1/4$ and $tB(x)>1/4$. The first piece has norm at most $1/2$ by heat contraction and integration first at each site. The squared Hilbert–Schmidt norm of the second is bounded by
$$
 C\sum_{x\in C\ {\rm sites}} B(x)\int_{1/(4B(x))}^{\infty} t^{-2}dt
 =4C\sum_{x\in C\ {\rm sites}}B(x)^2 .
$$
On unit vectors in the singular subspace of $T$ with singular values at least one the second piece has norm at least $1/2$. Summing over an orthonormal basis bounds the retained rank by $16C\sum_x B(x)^2$. Sum over the cells and add the $12V/b^4$ original physical rows to obtain (1). The argument is local to each cell and does not diagonalize the global fine gluino.

Factor each sparse pin as $K_C^*K_C$ with rows in its real colour-site range times all four spin slots. An orthogonal change of real basis there induces determinant $(\det O)^4=1$ on the full Grassmann block. If that range has dimension $q$ before spin, the auxiliary charge Pfaffian is $(-1)^q$, since one original four-spin charge block has Pfaffian $-1$. Thus the [complete Grassmann identity and orientation](adaptive_physical_block_lift.md) and [terminal rank modification](adaptive_original_terminal_ratio.md) apply without choosing an orientation of the colour-site eigenspace. Equivalently one may use the positive square root in the full cell space and integrate its zero directions as normalized identities. Spectral projectors of the real matrices are Borel even at a threshold crossing.

On the [original running family](running_energy_law.md) the normalized zero-mass and $1/N$-mass laws give probability at most $e^{-cV}$ to $E>C_1 V/\beta$, with $C_1>9/2$ fixed and $c>0$ sufficiently small. The complete terminal density is bounded by a fixed multiple of $G_3\le p_{1/N}$, and $\log(Z_{1/N}/Z_0)=o(V)$ by [relative pressure](massless_relative_pressure.md). Thus omitting this shell complement has exponentially small cost also in original vacuum units. On the shell (1) gives the stated $C_0V/\beta$ bound. In particular positivity of the restricted denominator relative to $Z_0$ and the equivalence of the reduced ratio follow as in the original terminal proof.

## Analytic lifted scalar and sparse positive correction

For $N\ge96$ let $\delta=s/(16\log N)$ and take, by real spectral calculus in every cell,
$$
 J_C=\tfrac1{14}\,\delta\log(1+e^{B_C/\delta}).
$$
Its eigenvalue at a real argument $x$ is at least $x_+/14$ and at most $(x_++\delta\log 2)/14$. In the sparse evaluation retain these very weights for $B_C>-s$ and set the others to zero. The resulting pin still dominates the positive part in (2). Let $A=D+t_bQ_b^*Q_b+\bigoplus_C J_C$, and use $A_{\rm act}$ for this sparse replacement. Every removed eigenvalue is at most $\delta e^{-s/\delta}/14=\delta N^{-16}/14$. As in the [positive trace comparison](analytic_adaptive_scalar.md), on every real field
$$
 0\le\log\frac{\operatorname{Pf}(CA)}{\operatorname{Pf}(CA_{\rm act})}
 \le \frac7s\operatorname{Tr}(A-A_{\rm act})
 \le 6V(\delta/s)N^{-16}.                                             \tag{3}
$$
This ratio multiplies both original densities equally at each field; all possible zeros are carried by the sparse residual matrices. Formula (3) supplies an explicit error for replacing the real scalar in the exact source polynomial by the analytic scalar.

There are absolute constants $c_1,c_2>0$ such that $A$ has a nonvanishing Pfaffian throughout the original simultaneous complex link chart of radius $c_1 s/\log N$. For $f$ graph-Lipschitz of constant one, on this disc,
$$
 \|e^{c_2 f/b^3} A^{-1}e^{-c_2 f/b^3}\|\le 56 b^2 .                    \tag{4}
$$
Consequently this choice also localizes the analytic fine inverse between separated support sets.

Here are details of the matrix functional calculus needed for (4). Extend the covariant form by its reversed transports and extend $d_f^2$ by its bilinear adjoint trace as in the analytic scalar proof. On a chart of radius $r\le c s$ the finite-incidence sum in $M(x)^2$ changes by at most $C(M(x)r+r^2)$. The positive square root, extended on the branch around its real value $M(x)\ge s$, consequently changes by at most $Cr$. The sparse nearest-neighbor stencil gives the same norm bound for changes of $L_C$. All unperturbed $B_C$ are Hermitian with a common norm bound $M_0$; their complex perturbation has norm at most $Cr$ uniformly over the whole simultaneous chart.

For any such matrix argument $X$, use Euler's product for $\cosh$ (equivalently divide the sine products at arguments $2z$ and $z$ and substitute $z=ix/(2\delta)$). In the real-centered analytic branch,
$$
 \delta\log(1+e^{X/\delta})
 =\tfrac12 X+\delta\log2+
  \delta\sum_{n\ge0\ {\rm cosh\ product}}\log(1+X^2/a_n^2),
 \qquad a_n=(2n+1)\pi\delta .
$$
The scalar identity extends by holomorphic functional calculus; the constant term means a scalar times identity. Suppose $r\le c\delta$. For $a_n\le2(M_0+1)$ write the logarithm as the sum of $\log(1+iX/a_n)$ and $\log(1-iX/a_n)$. Each $a_n\pm iX$ has real part at least $a_n/2$, including on the interpolation to the Hermitian center. The integral for the difference of the two matrix logarithms about that center, using resolvents at $a_n+u\pm iX$ with $0\le u<\infty$, gives a bound $Cr/a_n$ since $\int_0^\infty(a_n/2+u)^{-2}du=2/a_n$. For larger $a_n$ the log series in $X^2/a_n^2$ gives a bound $Cr/a_n^2$. These difference estimates also hold in trace norm with $Cr$ replaced by a bound on the trace norm of the argument difference. Summing the arithmetic sequence of $a_n$ gives a perturbation bound $Cr[1+\log(1/\delta)]$ for $J_C$. All branches and series are regular on the declared disc. Since $b\le N$ and $N\ge96$, $1+\log(1/\delta)\le C\log N$.

At a real center each $J_C$ has bounded norm and is supported on a single cell of diameter at most $4b$. For the weight in (4), divide its restriction to each cell by its smallest value there. The conjugation error on $J_C$ is then at most $C(e^{4c_2/b^2}-1)$, and the norm of its complex perturbation after weighting is at most $C e^{4c_2/b^2}r\log N$. Disjoint cell supports give these same bounds globally. The original transported top projection, multiplied by $t_b$, has conjugation cost at most $t_b(e^{4c_2/b^2}-1)$ by its site row and column sums and complex perturbation cost $Cr$ by its path lengths and $t_b b\le3$. The weighted Wilson contour bounds the corresponding costs for $D$ by $C c_2/b^3$ and $Cr$. By (2) choose $c_2$ and then $c_1$ small enough to bound the entire perturbation about the real unweighted $A$ by $s/28$. The inverse series gives (4), and the homotopy of positive real Pfaffians fixes its analytic log branch.

For a single marked link the holomorphic derivative of $M$ is supported at boundedly many sites, with norm bounded uniformly also on a fixed smaller disc, by the same bilinear trace and square root bound. The corresponding derivative of the cell hopping matrix has fixed rank. Using the trace-ideal estimates in the cosh product above gives $\|\nabla_e J\|_1\le C\log N$; only boundedly many cells meet this mark in their stencil or potential. The marked top projection and Wilson contour have uniformly bounded trace derivatives there. Thus on the smaller chart $|\nabla_e\log\operatorname{Pf}(CA)|\le C b^2\log N$. Applying the ordered exponential-parameter Cauchy estimate from the [analytic scalar proof](analytic_adaptive_scalar.md) gives $j!(C b^2\log N)^j$ for $j\ge1$ ordered marked derivatives. These bounds apply to the lifted scalar. A uniform bound on the ratio of the two reduced integrals under the original gauge measure remains open.
