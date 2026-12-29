# The marked row action, the output graph and the repair event

The following paragraphs clarify the scope of the cancellation in [the ordered calculation](../28/README.md). The four-site refinement is an analytic application of Joint Variation (1) on its stated A history.

## Which terms a frame variation cancels

Use the corrected reference rule of Words and its erratum, $X_i\Omega_+=0$, or equivalently $\beta_0 D_i=0$ for $\beta_0(v)=\langle\Omega_+,v\rangle$ and $D_i=X_i^\dagger$. Then $\{X(x),D_i\}=x_i$ for a **row** $x$. An incoming adjoint meeting $X_{i_1}\cdots X_{i_m}$ from the right deletes the $r$th occurrence with sign $(-1)^{m-r}$. In $D_iX(k)$ the remaining $X(k)$ crosses that same suffix to fill the deleted position. The two signs cancel. In $X(k)D_i$ one must first include the scalar hit $k_i$ and reverse the sign of the mixed term. The uncentered source contraction is $-(C^{-1})_{ji}=(C^{-1})_{ij}$ in Words (3) before the two field phases. Unequal birth times have the contact of Chain (5).

Retained uses $\beta_0 X_I X_{b(O)}v$ in that order. Interchanging the blocks multiplies this by $(-1)^{|I||O|}$. In particular, the right exterior multiplication in Chain (4) and the left exterior multiplication from a differentiated retained row have distinct placement conventions. In the latter operation the additional microscopic coordinate goes directly after $I$.

For a real skew color generator $A$ acting identically on the spin partners, write $Gx=xA$. On plus, in the rotated basis, $A_{ji}X_jD_i$ becomes $A_{ij}D_iX_j$ after reordering since $A_{ii}=0$. On minus this last order already holds. Hence commuting $d\Gamma(A)$ past the full word produces one $G$ variation of each row and the term at the bra vanishes. For a general admitted link derivative the plus diagonal trace cancels only after the conjugate imaginary diagonal entries are paired. The mixed block remaining after reordering and the two off-diagonal chiral blocks still require their own treatment.

Let $b$ pull output rows back to the microscopic space. A simultaneous change of all link and site frames, with the induced root action $R$ and fixed waves, has $\dot b=b\circ R-G\circ b$. For arbitrary variations put
$E_b=\dot b+G\circ b-b\circ R$ and $w=\dot v-d\Gamma(A)v$. In a product the intermediate frame drops out because
$E_{b\circ c}=E_b\circ c+b\circ E_c$. At fixed external rows $x_i$, the ket and column contributions together are

$$
 \beta_0(\partial_G X_I)X_{b(O)}v
 +\beta_0 X_I D_b(b\circ R)v
 +\beta_0 X_I D_b(E_b)v
 +\beta_0 X_I X_{b(O)}w .
$$

Here each variation sums single row replacements in place. For a pure frame motion $E_b=w=0$. The sufficient zero conditions are $Gx_i=0$ on every measured occurrence and $b(Ro)=0$ on each retained test $o$ (in particular $R=0$ suffices). The first condition is the hypothesis `fixed` in `retained_fixed`. Keeping the row coefficients constant along the curve only says $\dot x_i=0$. If the profiles themselves vary, add the measured row action of $\dot x_i$ by the product rule. A contragredient variation $\dot x_i=-Gx_i$ cancels the corresponding term.

For a direct check use three empty minus slots, $X_i=a_i$, an empty output list, $v=a_2^\dagger a_3^\dagger|0\rangle$ and the constant measured rows $e_1,e_3$. Let $A_{12}=1,\ A_{21}=-1$ with all other entries zero. Then $d\Gamma(A)v=a_1^\dagger a_3^\dagger|0\rangle$ and
$\langle0|a_1a_3 d\Gamma(A)v=-1$. The measured term is likewise $\langle0|a_2a_3v=-1$. This is a finite CAR check on arbitrary kets. It shows why constant test labels alone do not imply zero.

For the actual restoration derivative, fix the base support, the priorities, the tags, the branch and the scalar gauge weight. Vary the original endpoint in every hybrid after its assigned change, including repeated copies. On positive support the finite list of hybrids remains admitted for a sufficiently small variation, with locally constant ranks. Rotation (2) then telescopes **on the occupied wedges** for the full product. Words (6) differentiates the final wedge with generator $[\dot\Pi,\Pi]$. This identifies one product-rule contribution. No derivative of a selector, individual frozen exceptional entry or gauge normalizer follows. For a simultaneous gauge variation the wedge derivative agrees with $d\Gamma(A)v$ on that wedge. A single link varied with all later fields fixed can have nonzero $E_b,w$. In left units its link residual is $\alpha_{xy}-A_x+\operatorname{Ad}_{U_{xy}}A_y$. Tree elimination leaves based holonomy derivatives on non-tree edges, including any seam data.

## Exactly what the projected CAR proves

Fix **one** orthogonal output projection $H$. In removal-row notation set
$p_i=a^\dagger((1-H)e_i)$ and $h_j=a(e_j^*H)$. Orthogonality identifies this row with the original removal argument $He_j$. The mixed anticommutator is $e_j^*H(1-H)e_i=0$ by idempotence. Together with the two same-type relations this lets $p_i h_j$ pass every word made of these projected letters. Individual odd letters anticommute. This argument requires the same $H$ at the two ends. With $H_1,H_2$ the mixed scalar is $e_j^* H_2(1-H_1)e_i$, which need not vanish. It says nothing about the original mixed $X,D$ contact or the two ordered incoming contractions $M,1-M$ of Determinant (7).

For the compatible invertible transfer, Determinant (5) gives $Y_z=-T A_G H$ with $\operatorname{ran}T\subseteq\ker H$. Stationary gives $C_s=(1-H)G_sH$. Thus $B=Y_z-C_s$ satisfies $(1-H)BH=B$. In the physical linear creation and dual removal representation,

$$
 \sum_{ij} B_{ij}p_i h_j=d\Gamma((1-H)BH)=d\Gamma(B).
$$

Both $C_s$ and $Y_z$ map the occupied space to its complement and kill the complement. All their pairwise products vanish. On the finite exterior space $\exp(d\Gamma(B))=\bigwedge \exp B$, as follows by differentiating each wedge factor. Consequently

$$
 e^{d\Gamma(Y_z-C_s)} \bigwedge(1+C_s)\Psi_H
 =\bigwedge\big[(1+Y_z-C_s)(1+C_s)\big]\Psi_H
 =\bigwedge(1+Y_z)\Psi_H .
$$

This fixes the **positive** sign and the order $p_i h_j$ in Integrand (1). Reversing the order negates the generator. As a finite algebra check take $H$ onto $e_1$, $Y=e_2e_1^*$, $C_s=0$ and $\Psi_H=e_1$. The prescribed order produces $e_1+e_2$ after exponentiation, the reversed order $e_1-e_2$. The Lean definition `graph` chooses the order, and `graph_difference` checks linear subtraction in that order. Subtraction by itself would work in either order. The physical graph identification above also uses the ranges and the Fock representation. The scalar $e^{I_s-I_{s+1}+\log\lambda_z}$, the same ordered Wick polynomial, gauge weight and wave continuation still accompany this graph. At singular compression keep the undivided determinant formula. At bare identity restoration the reference graph is zero. The low Taylor comparison with its spin qualification does not set $Y_z-C_s$ identically to zero.

## The deterministic window and the four vertex flags

Fix the cutoff and bond $e$. Let $Q_{e,N}$ contain all plaquettes in a deterministic unchanged-link test window, before sampling. Require $t_N\le t_{{\rm rep},N}$ for the actual cap. A repair change implies some $p\in Q_{e,N}$ has chord strictly greater than $t_N$. This is a one-way implication. Keep the larger dependency and instruction records, with shared priorities, even on unchanged edges. The statement concerns repair of the original link. Clipping, selection changes and other differences need their own support implications.

The singleton bound in [the ordered calculation](../28/README.md) applies upon choosing one deterministic vertex for each possible failed plaquette and summing over possibilities. One can do better on the specified microscopic A ensemble. Write $F_v$ for the event that the site $v$ belongs to the microscopic flag set. Startup §1 flags **all sites** on a failed plaquette. Hence, for the ordinary square plaquettes with four distinct vertices,

$$
 {\bf1}_{\{U_{*,e}\ne U_e\}}
 \le\sum_{p\in Q_{e,N}} {\bf1}_{B_p},
 \qquad B_p=\bigcap_{v\in V(p)}F_v .
$$

Each $B_p$ requires four prescribed **site** events. Sites §2 marks each distinct assigned site once, even within one group. Startup §4 has already allowed as few as one failed plaquette per four flagged sites. This use of the four-site version of Joint Variation (1) does not count four independent plaquette failures. Merge repeated queries of the same site or seed first. For other test conventions use the actual number of distinct allowed site labels, or the singleton argument.

Use $y=x_N$, $S_N=\exp((\log\log y)^2)$, $t_N=S_N/\sqrt y$, and $\varepsilon=10^{-9}$. Let $d\nu=d\mu/\mathcal Z$ be the original gauge product with the complete auxiliary history and its one positive denominator. At fixed retained level and period in Joint Variation §1, take a fixed list $J$ of $\ell$ microscopic centered coordinates. For $\rho=\exp(-S_N^{3/2})$, (1) with $q=4$ and all distance gains discarded yields

$$
 \int {\bf1}_{B_p}\|T_{J,t}\|\,d\nu
 \le C_{t,d,\ell,4}\rho^4 y^{\ell\varepsilon}.
$$

The probe count in each use is four, independently of the number of possible plaquettes. For a finite sum of measurable vectors $u_i$ supported on the corresponding repair changes, with $\|u_i\|\le A_i\|T_{J_i,t}\|$ and deterministic $A_i\ge0$, put $k_N^\square=\max_e|Q_{e,N}|$. For bounded list lengths, the triangle inequality and the preceding indicator bound give

$$
 \int\Big\|\sum_i u_i\Big\|\,d\nu
 \le C k_N^\square \rho^4\sum_i A_i y^{|J_i|\varepsilon}.
$$

This is `repair_sum` with the compound events $B_p$ and separate applications by list length. It uses uniform prescribed-probe bounds for the fixed residual words. Expand any history-dependent choice of a word with deterministic envelopes **before** applying that bound. The same argument with a single assigned vertex costs $\rho$ and is valid under just a singleton estimate. Never replace the window by one random witness at the prescribed-witness price.

For an inspection radius $R_N$ in microscopic units, four-dimensional counting gives $k_N^\square\le C(1+R_N)^4$. Use the delayed radius estimate only for windows covered by the actual schedule. A halo for grouping or a larger support for dependence need not have that radius. No fixed-radius assumption across all step indices is used.

## What the estimate leaves

On the original positive support $\|1-H_W^2/256\|\le511/512=q_0$ for the Wilson kernel $H_W$. Differentiating its sign series at one bond bounds the $n$th term by $C(q_0^n+nq_0^{n-1})$ for $n\ge1$, with a separate bounded zeroth term. A nonzero derivative has both endpoints within $C(n+1)$ of the bond, hence at most $C(n+1)^8$ endpoint pairs. A small exponential in the sum of the two distances is summable against this series. The undifferentiated projector has uniformly summable exponential rows and columns by the same finite propagation argument with one endpoint fixed. Multiplication in $[\partial_e\Pi,\Pi]$ preserves these bounds at a smaller rate. This gives deterministic entry envelopes prior to the prescribed probes.

For a list of length $m$ let $\alpha_e^\prime$ be the scalar coefficient of a tagged unit link direction on a history and take $A_1=\sum_e\sup|\alpha'_e|$, $A_\infty=\max_e\sup|\alpha'_e|$ and $R_*=C_{\delta,t}M^{-5/2+\delta}$ for $M=M_{t,N}$ and any fixed $\delta>0$. The suprema range over admitted histories. Each surviving adjoint costs at most $R_*$ by the individual column bound and the Hilbert norm of exterior multiplication. A hit on a measured slot fixes one endpoint, leaving a bounded exponential sum over the other endpoint and the bond. This costs at most $C m A_\infty$ for the first hit, with the bounded remaining choices absorbed at fixed $m$. The no-hit terms with $j=0,1,2$ surviving adjoints have $m+2-j$ remaining centered coordinates. Thus the respective bounds, up to fixed constants, are

$$
 k_N^\square\rho^4\, m A_\infty y^{(m+2)\varepsilon}(1+R_*)^2,\qquad
 k_N^\square\rho^4 A_1 y^{(m+2-j)\varepsilon} R_*^j .
$$

They apply only to the repair-supported tagged contributions described above. With $A_1=O(M^4)$, $A_\infty=O(1)$ and a delayed polylogarithmic window, the two-adjoint bound vanishes for $\delta<1/2$. Since $y=x_t+(11/(3\pi^2))\log M$, $4S_N^{3/2}=o(\log M)$, while $S_N^{3/2}/\log y\to\infty$. Even the four-site improvement therefore leaves the absolute one-adjoint and two-$X$ estimates insufficient at unit weights. This gives no lower bound on the actual contributions. The P ensemble, the tilted free Gaussian probabilities and arbitrary unmatched predicates have no prescribed-probe estimate supplied by this argument.
