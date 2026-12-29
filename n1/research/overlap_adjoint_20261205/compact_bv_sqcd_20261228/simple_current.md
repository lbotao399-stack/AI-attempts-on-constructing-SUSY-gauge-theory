# The supercurrent for simple color and a change in the contact rule

We consider pure one-gluino theory on [the fitted trajectory](simple_flow.md). The channel calculation and the contact selection rule below are algebraic. The coefficient estimates use the same analytic hypotheses as the fit, with the marked estimates specified in section 3. The output here is a finite-array statement before taking expectation quotients. We identify the additional input for the remaining relevant row.

## 1. The rows and their charges

Use the spin conventions of [BV](bv.md), the **physical** color metric $-2\operatorname{Re}\operatorname{tr}_L(XY)$, and the positive exponent of [Regulator](regulator.md). Use $m=2h^\vee$ for the cyclic order and $g_0^2=2l/\beta_{\rm bare}$. All other levels, $h_s$ (the letter weight), $t_s$ (the link size), the signs and the caps are as in [Start](simple_start.md) and [Flow](simple_flow.md). All repository inputs below refer to the revision in Start. In particular we use the conventions of [Separated (4)–(11)](../overlap_supercurrent_separated_dec25.md), [Breaking (1)–(7)](../overlap_complete_breaking_dec26.md) and [Schedule breaking (1)–(11)](../overlap_schedule_breaking_dec26.md).

Let $X$ denote a **centered letter**, independent of the link derivative $\mathcal X_\nu^a$ which is the sum of the two link derivatives at the ends at $o$ of the outgoing and incoming bonds in direction $\nu$, as in [Ward (2)](../ward20_current_and_defect.md). Let $E_\nu^a$ be $g_0^2/2$ times that derivative of the log gauge weight, always taken with the weight at zeros. The operator $F$ is the Lie projection of the four-leaf clover and $D$ the half-overlap. In field order with all outputs projected onto plus set
$$
\begin{aligned}
 h_Nt_N \mathcal E_1(o)&=2\gamma(F(o))\cdot(P_+DX)(o),\\
 h_Nt_N \mathcal E_2(o)&=P_+\sum_\nu\gamma_\nu
 \left(E_\nu(o)\cdot X(o)+\tfrac{g_0^2}{4} X^a(o)\,X^T C(\mathcal X_\nu^aD)X
     +\tfrac{g_0^2}{2}\left[\tfrac12\operatorname{Tr}(\mathcal X_\nu^a D)X^a(o)
                    -((\mathcal X_\nu^aD)X)^a(o)\right]\right),\\
 S_\mu&=P_+\gamma(F)\cdot\gamma_\mu X,\qquad T_\mu=P_+\sum_\nu F_{\mu\nu}\cdot\gamma_\nu X,\\
 h_Nt_N(O_1,O_2,O_3)&=\left(\sum_\mu\partial^c_\mu S_\mu,\
          \sum_\mu\partial^c_\mu T_\mu,\
          P_+\sum_{\mu\nu}(\nabla^c_\mu F_{\mu\nu})\cdot\gamma_\nu X\right).
\end{aligned}                                                        \tag{1}
$$
Full $X$ on two-slot forms includes the positions and the color sums. All differences are unit lattice differences. The last two contractions in the second row are the one-slot correction (9a) of Separated. The deletion formulas use the same anticommutators as [Start (2)](simple_start.md#2-occupied-rank-and-the-correct-cyclic-average) in every color. Contracting within the bilinear gives the trace with coefficient one half, and contracting the first letter with its two positions gives the sum with the opposite sign. Equivalently use [the two deletion equations](../overlap_composite_contacts_dec25.md) before multiplying by any spectator. With deletions across the spectator included on the variation side this gives the exact undivided identity
$$
    I\big((\mathcal E_1-q\mathcal E_2)(f)\,A\big)=I(\delta_f^q A).   \tag{2}
$$
Here $\delta_f^q$ denotes the scaled variation of Breaking (2), with $q$ multiplying the link variation and all its deletions, and $I$ includes the original gauge constant. In particular no substitution of a centered letter for the integration variable is made across a coincident product without the contact terms. Equation (2) is independent of any field equation on spectators. The bosonic forces are derivatives of $2\sum_p(l-\operatorname{Re}\operatorname{tr}_LU_p)$ and of the actual collar. The measure parts of the proof use Haar invariance in the two directions and the skew Berezin quadratic. The product and Bianchi defects are identities of Clifford matrices and covariant differences once $F$ takes values in the adjoint. Thus all six summands of $b=\mathcal E_1-\mathcal E_2-O_1$ are given by the table of Breaking with these replacements.

The positive output of $\gamma_\nu$ takes its external letter from $X_-$. The two extra letters may have charge $-2,0,2$ together. A linear row can only have charge $\pm1$. Hence the possibilities for $\mathcal E_1,\mathcal E_2$ are
$$
        \{-1,+1\},\qquad\{-1,+1,-3\}\pmod{2h^\vee},               \tag{3}
$$
respectively. Only at $h^\vee=2$ does $-3$ coincide with $+1$. Every part of the product, Bianchi, force and collar terms has charge $-1$. All further splittings use (3) and the actual cyclic projection of Start. The rows are invariant under the compact Chevalley involution $\iota$. Indeed $L\circ\iota$ is equivalent to $\overline L$ by the character test on a maximal torus. The real chord, collar and Lie projection are equivariant, the adjoint matrices are related by a constant orthogonal map, and all color tensors of (1) use only intrinsic derivatives and metric contractions. Include $\iota$ in the auxiliary symmetries as in Start section 3. This symmetry has a specific use below.

## 2. The small field spaces

There is one invariant metric in two colors. In three colors there is the alternating bracket tensor $f$ and, only for $A_r$, $r\ge2$, a symmetric tensor $d_{abc}$, the polarization of $i\,\operatorname{tr}_{\rm def} X^3$ on anti-Hermitian matrices. To prove completeness, the multiplicity of $V_\lambda$ in $V_\lambda\otimes\mathfrak g_{\mathbb C}$ is the size of the support of its Dynkin labels. In the Weyl numerator take the coefficient at $\lambda+\rho$. Identity gives rank. For any other contributing reflection product $w$, $\alpha=\lambda+\rho-w(\lambda+\rho)$ must be a positive root. Norm equality gives $\langle\lambda+\rho,\alpha^\vee\rangle=1$, possible only at a simple coroot with $\lambda_i=0$. Regularity then gives exactly the simple reflection, contributing $-1$. Apply the formula to the highest root. Its support has size two for $A_{r\ge2}$, one otherwise. For example, in the labeling of [Representations](representations.md) the supports are
$$
\begin{array}{c|ccccccccccc}
 & A_1&A_{r\ge2}&B_2&B_{r\ge3}&C_r&D_r&E_6&E_7&E_8&F_4&G_2\\ \hline
 &1&1,r&2&2&1&2&6&1&7&1&2
\end{array}
$$
by taking the dominant long root. The bracket is fixed by every automorphism and the symmetric tensor changes sign under $X\mapsto-X^T$. Thus the latter is absent in the $\iota$-even rows. It remains in [the full space of fields](jets.md).

Here is the complete constant and first-profile counting through combined dimension $9/2$ for an $\iota$-even plus spinor. Use the spin lift of the orientation-preserving signed permutations. A profile derivative carries one vector and one unit of dimension.

| Charge | Constant at $7/2$ | One profile derivative on $7/2$ | Constant at $9/2$ |
|---|---:|---:|---:|
| $-1$ | 0 | 2 | 3 |
| $+1$ | 1 | 0 | 0 |
| $-3$ if distinct | 0 | 0 | 0 |

There are no lower single-spinor fields. At $7/2$ the only possibility is $F X$. A lift of inversion acts by $\Gamma$, ruling out $X_-$ without an extra derivative and $X_+$ with one. For $X_+$, $\operatorname{Hom}(S_+,S_+)$ contains a scalar and a self-dual bivector (or the other duality for the opposite choice of orientation). The two bivectors are inequivalent irreducibles already on this group. In the quaternion description conjugations by the units give the independent pair flips on each triplet and simultaneous cyclic permutation of $i,j,k$ permutes its three axes. This leaves one map $\gamma(F)X_+$. For $X_-$ the spin homomorphism space is the vector. In a rank-four invariant tensor with one skew pair, pair sign flips allow only pairings or four distinct indices. Permutations give the metric contractions and the alternating tensor. Skewness leaves two tensors, spanned by $S,T$ on a profile derivative, or by the two contractions with $F\nabla X$. For $(\nabla F)X$ the linear Bianchi identity removes the alternating contraction. In $O_1,O_2$ the $F\nabla X$ coefficients span these two directions, and $O_3$ has only the remaining $(\nabla F)X$ part. Their independence can also be read off from the single- and triple-gamma terms.

The three gluinos with color $f$ have spin $\operatorname{Sym}^3(S_+\oplus S_-)$. The terms with one or three minus spinors fail the inversion test. In $S_+\otimes\operatorname{Sym}^2S_-$ the right quaternion units have no invariant on the triplet. To exclude $\operatorname{Sym}^3 S_+$ restrict to simultaneous conjugation by the 24 binary tetrahedral units, all of which preserve the coordinate axes up to signed permutations. The sum of the products of the two characters is $2\cdot8+6\cdot0+16\cdot(-1)=0$, since for a spin trace $a$ the cubic character is $a^3-2a$. This excludes also the $+3$ representative of $-3$ when $h^\vee=3$. Without $\iota$, $\bigwedge^3(S_+\oplus S_-)$ from $d_{abc}$ **does** have a plus spinor, of charge $-1$. Dropping that field without a symmetry justification would lose a marginal reading.


## 3. What follows on the interacting history

Use the estimates of Flow with [Fixed marks sections 2–3](../overlap_order_marks_dec26.md) and [Columns (2)](../overlap_schedule_columns_dec26.md) for one distinguished occurrence, through weight $11/2$. Explicitly the marked input we use is the single-child bound $C_j R^{-w}$ for zero readings below $w$, with error $C_j R^{-w-1}$ in the leading and lower readings after the leading map is removed, $R=L_{s+1}$, $j=J_{s+1}$. The leading map multiplies a type of $n$ curvatures and $k$ slots by $R^{-w}(t_s/t_{s+1})^n(h_s/h_{s+1})^k$. These are analytic inputs on the new color arrays. They concern linear transport, without a hypothesis of conservation of any current. Here and below take $J_0$ sufficiently large and increase the lower bounds on $L(j)$ before setting the delays to pay $(4C_j)^{1000j}$ for all the finitely many constants in this section, with $C_j\ge j$ and nondecreasing.

To detail the use of these hypotheses, in the pure linear step there is still no one-slot invariant, and no new reading below $7/2$ in odd parity. In the comparison of a short mark to its Taylor polynomial, radial potentials, band projections and color-covariant differences use [Jets section 1](jets.md#1-the-input-spaces) with the new independent tensors, including the $d_{abc}$ terms before projection. At the flat pullback each spin row has identity color, and each linearized link is a scalar color copy of the stationary gauge row. Each extra lower-order curvature conversion uses an additional $t_s$ or the moment gain of Columns. Absolute bounds on the remaining terms use the fixed-color norms as in Flow section 4, including the mark at the root. In particular for $D$, $\mathcal X D$ and its trace use [Start section 4](simple_start.md#4-initial-collar-and-kernel-bounds) in whole blocks. A length-$n$ chain with one derivative costs at most $C_j(1+n)^{C'_j}e^{-cn}$ in the differentiated kernel before cover cost. The trace closes this chain at the marked link. Its connected cover costs $e^{C(1+n/b_N)}$ by following the chain rather than filling its enclosing ball. After delay these series are summable. Failed tests of the physical collar use the bounded weighted derivative and startup gain, without a logarithm. Factors of $t_N^{-1}$ and fixed powers of $\beta_{\rm bare}$ there are absorbed by the exceptional gain. Thus (1) is an admissible set of raw rows in the marked estimate. In particular all color sums are at most fixed constants per slot, block or marked point, with the slot weight and rate choices of Start and Flow. The following deduction keeps the dependence on $R$ explicit.

**Conclusion.** In charge $-1$ there are bare coefficients $q_N,u_1,u_2$ such that
$$
 |q_N-1|+|u_1-1|+|u_2|\le C L_N^{-9/10}+o(1).                    \tag{4}
$$
The array of $\mathcal E_1^{(-)}-q_N\mathcal E_2^{(-)}$ minus the fitted local field of section 2 with zero $O_3$ coordinate has norm at most
$$
           C_{J_N}\prod_{i=s+1}^N C_{J_i} L_i^{-3/2}              \tag{5}
$$
at level $s$, with the usual bounded enlargements of the constants. On summation the fitted field is the divergence of $u_1 S+u_2 T$ in the units of (1), up to currents on the order-three Taylor error of the profile. The six terms in $b^{(-)}$ each admit a field plus a remainder (5), and every coordinate of each such field tends to zero. The charge $-3$ when distinct obeys (5) on its own. These bounds are uniform in period and are assertions on one insertion. The other output chirality is obtained by reflection.

*Proof.* Sum over descendants keeping the root of the transported array and take profile norm $\max_{i\le3} a_s^i\|\partial^i f\|_\infty$. On charge $-1$ write $c=(v,x)$ for the coefficients read on linear profiles $(y-o)_\mu/a_s$ at $7/2$ and on the constant profile at $9/2$. Use the bases $S,T$ and $O_1,O_2,O_3$ respectively. Let $\mathcal D_N[c]$ be the corresponding raw stencils on $a_N\partial f,f$. Use their transported images at level $s$ normalized to have these same readings and denote them by $\mathcal D_s$. Write $T_s^\Sigma$ for transport with the sum over children of a root.

For a zero-reading remainder the constant, linear and rest of the Taylor expansion at a child cost respectively $C_jR^{-11/2}$, $C_j R^{-1}R^{-9/2}$ and $C_j R^{-2}R^{-7/2}$ on the parent profile ball. Indeed the profile is evaluated only on descendants of that child. The quadratic Taylor error has this bound also in the child norm. Multiplying by $R^4$ gives a gain $C_jR^{-3/2}$. This proof applies verbatim to the whole distinct $-3$ channel. For nonzero readings the linear displacement of the child center from the parent contributes to $v$ through a constant test. It has no leading $7/2$ reading, so the second marked estimate at $9/2$ gains one order there. The remaining linear test has factor $R^{-1}$, and all five fields have one curvature and one slot. Consequently
$$
 T_s^\Sigma\mathcal D_{s+1}=\mathcal D_s M_s,\qquad
 \|R^{1/2} M_s-H_s I\|\le C_j/R,\qquad H_s=\frac{t_sh_s}{t_{s+1}h_{s+1}}\in[1/2,2].    \tag{6}
$$
Here $R^{1/2}$ denotes the positive square root of the blocking ratio. To see that this recursion is bounded, split each column first into fixed stencils carrying the reading and a remainder. The transported stencils cost $C_jR^{-1/2}$. The remainder costs $C_jR^{-3/2}$ times its norm. Use $\|M_s^{-1}\|\le4R^{1/2}$ to define the next columns by (6). At an order transition use the coarse fixed stencil bounds for the leading terms, as in Columns section 3, and pay the incoming constants in $C_j/R$. Equivalently one can keep the one-mark norms and stencils at a fixed order through $11/2$ throughout, using the higher output reserves. This gives the bounded induction and the inverse bound for (6).

Start $Q_N=G-\mathcal D_N[c_N]$ for any of the raw rows of charge $-1$, with $c_N$ its reading. At each step put $z_s=\operatorname{read}(T_s^\Sigma Q_{s+1})$ and $Q_s=T_s^\Sigma Q_{s+1}-\mathcal D_s[z_s]$. Both satisfy (5). Set
$$
     w(G)=c_N+\sum_{i<N}(M_i\cdots M_{N-1})^{-1}z_i .              \tag{7}
$$
The correction is bounded by $C_{J_N}\sum_{i<N}\prod_{k=i+1}^N(4 C_{J_k}/L_k)$, at most $C L_N^{-9/10}$. At level $s$ the terms with $i\ge s$ have canceled and the coefficients from $i<s$ cost a convergent geometric sum times (5), using $(M_i\cdots M_{s-1})^{-1}$. This proves (5) after subtracting the field with readings (7).

For the bare readings on linear potentials in the physical orthonormal basis, the projected clover has identity response. The Wilson Hessian is that of $\tfrac12\sum\|dA\|^2$, so the symmetrized force is the divergence at the site on affine curvatures. The collar adds exactly $2\kappa_w/\beta_{\rm bare}$ times this linear response by Start (4). The clover and central differences give zero on the linearized Bianchi remainder, while the product error has a difference on each factor and vanishes in these tests. At zero field $2D(p)-i\gamma\cdot\sin p=O(|p|^2)$. The trace and contraction corrections of (1) and the three-slot term cost at most $C h_N^2g_0^2/t_N$ by the block bounds. The profile derivative coordinate is zero for a point row. The readings are therefore
$$
 c_N(\mathcal E_1^{(-)})=(0,0;1,0,1)+o(1),\quad
 c_N(\mathcal E_2^{(-)})=(0,0;0,0,1)+o(1),\quad c_N(b_i^{(-)})=o(1)
$$
with errors bounded by $C(t_N+h_N^2g_0^2/t_N+\kappa_w/\beta_{\rm bare})$, tending to zero after the delays. The $O_3$ term in the first row is the product-rule identity for the divergence of $S$ on these readings. Divide the third $x$ coordinate of $w(\mathcal E_1^{(-)})$ by that of $w(\mathcal E_2^{(-)})$ to obtain $q_N$. For their difference with this coefficient let $u=(x_1,x_2)-v$ in (7). Centered summation by parts trades the two $v$ terms for negative divergences with an $O(a_N^3)$ profile error. This proves (4) and all assertions about the separate summands.

In charge $+1$ repeat the construction with just the $\gamma(F)X_+$ column and $R^{-1/2}M_s^+=H_s+O(C_j/R)$. The zero-reading part still costs (5). In particular the coefficient left at level zero for either field equation can be bounded by (5) **if** the divided expectation error is bounded by a period-dependent constant times (5) and the equation has exponentially small separated expectation against a word pairing with that column by at least $c>0$. This follows by taking that pairing in the expansion. A nonzero separated pairing at each individual lattice from [the Ward determinant](simple_ward.md) need not give this uniform lower bound.


## 4. Parity at a collision

For a physical monomial with $n_\pm$ letters, $n_F$ curvatures and $D$ derivatives, write $w=2n_F+3(n_++n_-)/2+D$ and $q=n_+-n_-$. Its sign under the chosen lift of inversion is
$$
         (-1)^{n_-+D}=(-1)^{w+q/2}.                               \tag{8}
$$
Suppose a plus row $G$ of (3) and fields with data $(w_i,q_i)$ contribute to a local term of weight $w'$ and charge $q'$ with $k$ derivatives on the test. Take integer representatives for the input fields and output from the actual monomials. Define
$$
    T=\frac{q_G+\sum_i q_i-q'}{2h^\vee},\qquad
    w_J=\frac92+\sum_i(w_i-4),\qquad \Delta=w_J-(w'+k).
$$
Then the necessary conditions on a power-counting subtraction are
$$
 T\in\mathbb Z,\qquad \Delta\in\mathbb Z_{\ge0},\qquad
 \boxed{\ \Delta\equiv \tfrac92+q_G/2-h^\vee T\pmod 2\ }.           \tag{9}
$$
In fact the row transforms with plus sign, so $w'+q'/2+k\equiv\sum_i(w_i+q_i/2)$ by (8). Substitution gives (9), including invariance under changing the chosen representative $q_G$ by $2h^\vee$. For ordinary collisions without the row use $w_J=4+\sum_i(w_i-4)$ and replace $9/2+q_G/2$ by zero. Apply these tests also to the identity output, of zero weight and charge.

For even $h^\vee$ this recovers the parity test of Breaking (6)–(7), with the $-3$ parity equal to that of $+1$. For odd $h^\vee$ one must check $T$. In particular for the $-1$ row with just one other nonidentity field of weight at most four, $|q_i|\le2$ and odd $T$ would require $|q'|\ge3$. Such a field costs at least $9/2$, leaving no room for the odd $\Delta$ required by (9). Hence the usual marginal rule on nonidentity outputs still works in this case.

**Example.** At $SU(3)$, take the $-1$ row, the negative spinor $J_-=\gamma(F)\cdot X_-$ of weight $7/2$ and a charge $-2$ vector of weight four, for instance
$$
      Y_\mu=\sum_{\nu,a}(X_-^a)^T C\gamma_{\mu\nu}\nabla_\nu X_-^a .
$$
The contraction $G_+^T C\gamma_\mu J_-\, Y_\mu$ has a scalar component of charge $-4$. The output $M_+=\sum_a(X_+^a)^TC X_+^a$ has charge $2$. These are allowed spin, color and $\iota$ types. There is no identical-slot cancellation in the input tensor on distinct source factors. In $Y$ the differentiated slot is independent and the bivector bilinear is symmetric in spin indices. This example needs no replacement of an explicitly differentiated scalar by a test derivative. The improper symmetry includes the reflected conjugate term. The data are $T=-1$, $w_J=4$, $w'=3$, $k=0$, $\Delta=1$. They allow a coefficient of degree one by power counting. More generally take $h^\vee-2$ such vector sources when $h^\vee$ is odd, pair the additional vector indices by metrics, and keep their profiles independent. The input charge is then $2-2h^\vee$ and the same test applies.

This is a permission by these symmetries only. It proves neither a nonzero contact nor a divergence. Integer charge is conserved on a fixed zero-index contraction, so the example also distinguishes locality estimates on changes of index from ordinary perturbative contractions. A useful sufficient way to recover the stronger parity rule would be to pay the required extra power on the index-changing pieces, with spectators retained. One cannot simply use conservation modulo four for the entire history.

[check_simple.py](check_simple.py) verifies the small spin multiplicities on all 384 lifts, the color supports, the two congruence tests, normalizations and the finite recursion identities. It does not test the multiscale analytic estimates.
