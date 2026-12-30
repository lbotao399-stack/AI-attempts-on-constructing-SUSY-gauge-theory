# Growth on a prescribed set of relative translates

## The assertion and the two tails

Let $k=4$ or $6$, $n=k-1$, $D=3n$. Write $i$ for the index of a retained physical period $d_i$ and $j$ for an index in the one common cutoff subsequence. The physical experiment is the unselected mixture on the four-antiperiodic A trajectory. Take $k$ copies of the same chiral bilinear $\varphi=\mathsf M_+$, each tested at unit integral. Use distinct fixed time cells with margins. The root is fixed, and follower $b$ moves by $\ell x_b$ for $x_b\in\mathbb Z^3$ independently of the others. Here $\ell=3^h/2$ is an admissible fixed cell side and $d_i/\ell=2H_i$ with $H_i\to\infty$. The [source review](AUDIT.md) gives the precise physical assumptions behind these choices.

Let $A_{ij,x}$ be the full integrated generating polynomial divided by its single empty coefficient. Extract the deterministic marked scalar $W_{ij,x}$, of zero body, and put $\mathcal R_{ij,x}=\exp(-W_{ij,x})A_{ij,x}$. Write $I$ for all $k$ labels and use
$$
 T_{ij}(x)=[I]\log\mathcal R_{ij,x},\qquad
 w_{ij}(x)=[I]W_{ij,x},\qquad K_{ij}(x)=[I]\log A_{ij,x}.
$$
Throughout, “eventually” means
$$
 \exists i_0\ \forall i\ge i_0\ \exists j_0(i)\ \forall j\ge j_0(i).
 \tag{1}
$$
All test data, $R$ and $\epsilon$ may enter both thresholds. The common limits of sublist moments are obtained by taking $j\to\infty$ at fixed $i$ and then $i\to\infty$. Each open neighborhood of the final moment contains the intermediate moment for large $i$, and then the cutoff tail at that $i$. This proves (1) for the neighborhood. Finite intersections keep this order. The argument only uses this direction of implication.

Define the centered roster and box
$$
 X_i=([-H_i,H_i)\cap\mathbb Z)^D,\quad
 F_R=([-R,R]\cap\mathbb Z)^D,\quad N_R=(2R+1)^D.
$$
The roster has $(2H_i)^D$ entries. The map $x\mapsto(x+H_i)\bmod 2H_i$ is injective coordinatewise on $X_i$, since the shifted coordinate already belongs to $[0,2H_i)$. In particular $R<H_i$ suffices for the whole fixed box. The labels are distinguished by time. Equal spatial displacements in different slots are admissible. No common translation of the root is counted.

**Theorem.** Assume the same selected moment limits, the sector square and the scalar shell inputs in the [review](AUDIT.md). Put $p_4=-2\xi^2$ and $p_6=16\xi^3$. There is a constant $C_k$ independent of $R,i,j$ such that for every fixed integer $R\ge0$ and $\epsilon>0$, eventually $R<H_i$ and
$$
 \sum_{x\in F_R}|T_{ij}(x)-p_k|<C_k+\epsilon. \tag{2}
$$
Consequently for every $Y\subseteq F_R$ at those same regulators, writing $\delta=C_k+\epsilon$,
$$
 \left|\sum_Y T_{ij}-|Y|p_k\right|<\delta,\qquad
 |Y|\,|p_k|-\delta<\left|\sum_Y T_{ij}\right|
 \le\sum_Y |T_{ij}|<|Y|\,|p_k|+\delta. \tag{3}
$$
The first conclusion controls the phase as well as the magnitude. The leading terms at $Y=F_R$ are $2|\xi|^2(2R+1)^9$ and $16|\xi|^3(2R+1)^{15}$ for the two magnitudes. For $\xi\ne0$ these are sharp in the order of choices just specified. No limit of $T$ or $w$ at a single placement is necessary.

## The finite logarithm

Use independent commuting square-zero variables for the labels. For tables indexed by subsets of the follower labels, multiplication is
$$
 (a*b)(S)=\sum_{U\subseteq S}a(U)b(S\setminus U).
$$
Associativity follows by the bijection $(U,T)\mapsto(T,U\setminus T)$ from $T\subseteq U\subseteq S$ to $T\subseteq S,\ V\subseteq S\setminus T$, with inverse $(T,V)\mapsto(T\cup V,T)$. For $f(\varnothing)=1$, the unique $J$ with $J*f=g$ is given by triangular subtraction, since the $U=S$ term is $J(S)$. In the nilpotent algebra $\log(f+z_0g)=\log f+z_0J$ for the root variable $z_0$. Indeed factor out $f$ and use $z_0^2=0$. All series terminate.

Write $\mathcal R=r+z_0d r$ and $\exp W=e+z_0 w_* *e$, so $w_*$ is the whole table of root coefficients of $W$. The two full tables are
$$
 f=r*e,\qquad g=d r*e+(w_* *r)*e .
$$
Both $r$ and $e$ have body one. Multiplying $(J(r,d r)+w_*)$ by $f$ gives $g$, hence uniqueness yields
$$
 J(f,g)=J(r,d r)+w_* . \tag{4}
$$
Thus $K=T+w$ on the full follower set. [Extraction](../XuGap/Sprint171Extraction.lean) proves the convolution identity, uniqueness and (4) from the two factors. The root log interpretation is the finite-algebra calculation above. In particular, no smallness of a nonempty moment is needed to justify division.

## The coefficient in physical units

The limits of the two full tables are $m_{|S|}$ and $m_{|S|+1}$ with $m_a=\int v^a\,d\mu$, using one probability measure and one value $v$. Exact vanishing of the finite one-point expectation implies $\int v\,d\mu=0$ by uniqueness of the ordered limit. The separate input $v^2=\xi$ almost everywhere gives
$$
 m_{2a}=\xi^a,\qquad m_{2a+1}=0.
$$
This calculation works also at $\xi=0$. Knowing only the mean of $v^2$ would not determine the higher moments.

Each entry of $J$ is a polynomial in the sublist entries. In the limiting table the coefficient with $s$ followers obeys
$$
 \sum_{b=0}^s {s\choose b} P_b m_{s-b}=m_{s+1}.
$$
The even $P_b$ through $b=4$ vanish. Then $P_1=\xi$, $P_3=\xi^2-3\xi^2=-2\xi^2$ and $P_5=\xi^3-5\xi^3-10(-2\xi^2)\xi=16\xi^3$. [MixedJet](../XuGap/Sprint171MixedJet.lean) verifies the binomial identity and lifts it to arbitrary labeled subsets. At each fixed placement $K_{ij}(x)\to p_k$ in (1).

## Cost of the extraction and growth

Use the grouped scalar estimates proved conditionally in the [source review](AUDIT.md#scalar-shells). In [Window](../XuGap/Sprint171Window.lean), `Charges` supplies the local shell data on $X_i$, with constants $A,D_0,L,q$ independent of period and cutoff. The bound from `Sprint110.ShellData.total` is
$$
 \sum_{X_i}|w_{ij}(x)|\le
 C_k=\frac{L^{15}A D_0\,20^{20}}{(1-e^{-1/2})(1-q)}. \tag{5}
$$
This cost applies to the extracted marked coefficients. The unmarked vacuum compensation cancels before (4). Restrict (5) to $F_R$ and use the finite sum of the converging quantities $|K_{ij}(x)-p_k|$. That sum is eventually less than $\epsilon$, with $R$ already fixed. Equation (4) and the triangle inequality prove (2). Restricting once more and applying the triangle and reverse triangle inequalities gives (3). This proof neither exchanges an infinite sum with a limit nor multiplies $C_k$ by the number of entries.

For a proposed finite budget $B$, fix $\epsilon=1$ and first choose $R$ with $N_R|p_k|>B+C_k+1$. If $\xi\ne0$ this can be done at either order. Only then use (1). Since the absolute sum on $X_i$ dominates the modulus of the signed sum on $F_R$, the former eventually exceeds $B$. The modulus of a signed sum need not increase under enlargement of the box. With a common positive lower margin $r\le\operatorname{Re}\xi$, [shared_margin](../XuGap/Sprint171Margin.lean#L40) gives both lower bounds on the same tails with $|\xi|$ replaced by $r$. The [source review](AUDIT.md#the-same-square-and-margin) identifies exactly what must be supplied for this specialization.

By multilinearity the signed box sum also tests one product, with each follower profile replaced by the sum over its $(2R+1)^3$ spatial translates. Within each slot the supports are disjoint with margins. The derivative suprema stay bounded, whereas the integrals grow. The union of supports changes with $R$. A bound whose constant depends on the compact support is consistent with (3).

## A finite error calculation by reference inversion

For this paragraph only, choose $c^2=\xi\ne0$ and use $\varphi/c$ in all slots. The reference moments are $1$ on even sets and $0$ on odd ones. At a single placement suppose every odd moment is zero, the empty moment is one and each nonempty even moment differs from one by at most $t$. Let $f_0,g_0$ be the reference tables without and with the root. For up to five followers the inverse $Q$ of $f_0$ has entries $1,-1,5$ at sizes $0,2,4$ and zero at odd sizes. At size four the check is $1-6+5=0$. The exact perturbation identity is
$$
 J-J_0 = B*Q,\qquad B=(g-g_0)-J*(f-f_0).
$$
It follows by first multiplying $J-J_0$ by $f_0$. The vanishing empty discrepancy ensures that only proper subsets of the current set contribute to the $J$ on the right. This gives a triangular proof with complex errors, without permutation symmetry of the finite table.

Write $b_s$ for a bound on $|B|$ at size $s$ and $e_s$ for a bound on the error on $J$. Odd moment selection kills the even sizes. The odd sizes give
$$
 \begin{aligned}
 b_1=e_1&=t,\\
 b_3&=t+3(1+t)t=4t+3t^2,\\
 e_3&=b_3+3b_1=7t+3t^2,\\
 b_5&=t+5(1+t)t+10(2+e_3)t=26t+75t^2+30t^3,\\
 e_5&=b_5+10b_3+25b_1=91t+105t^2+30t^3 .
 \end{aligned}
$$
These are the sharp worst-case errors for unrestricted tables with the indicated entrywise bounds. Put every size-two entry equal to $1+t$, every size-four entry to $1-t$ and every size-six entry to $1+t$. The recursion gives $J_3=-2-e_3$ and $J_5=16+e_5$. This equality example is algebraic. Realizability by a physical measure is not required for the upper bounds.

For arbitrary per-placement $t_x$, (2) has a finite, non-strict version with right side $C_k^{\rm norm}+\sum_{x\in F_R}e_n(t_x)$ and normalized $p_4=-2,p_6=16$. At $t_x\le1/10$, the signed sum has modulus at least $1.27N_R-C_4^{\rm norm}$ or $5.82N_R-C_6^{\rm norm}$. To restore physical units multiply all terms by $|c|^k$, by multilinearity. [Perturbation](../XuGap/Sprint171Perturbation.lean), [Finite](../XuGap/Sprint171Finite.lean) and [tenth](../XuGap/Sprint171TerminalWindow.lean#L25) formalize the bounds. The original-unit asymptotic theorem does not use this normalization.

## Why no period rate follows

**An exact table in Lean.** Take $H_i=9^i$, so with the stated $\ell$ the physical periods are $3^{h+2i}$. Use the probability measure $(\delta_1+\delta_{-1})/2$ and $v(z)=z$. At period $i$ use the common random sign at the root and at spatial offsets of norm at most $i$, and the value zero elsewhere. Make the table independent of the cutoff and take $W=0$. Every sublist moment is its mixed limiting value times the product of the masks of its followers. This product factors across a subset and its complement, so the triangular inverse has the same mask. All cutoff limits exist and every fixed placement eventually has its limiting values. Zero fees provide the required shell data. Exactly
$$
 \sum_{X_i}|T|=|p_k|(2i+1)^D,\qquad
 (2i+1)^D(i+1)\le (2H_i)^D .
$$
The second inequality follows from $(2i+1)(i+1)\le9^i$ by induction. [Test.counterexample](../XuGap/Sprint171TerminalWindow.lean#L58) realizes all these hypotheses at $\xi=1$ and proves that any absolute budget is eventually exceeded while the fraction of the roster lies below every prescribed positive constant. This example tests the formal assumptions. Its finite tables distinguish a spatial origin.

**A translation-invariant check in ordinary probability.** A second example avoids a preferred origin. On the spatial cell torus of side $M=2H$, attach to each site an independent continuous uniform priority and an independent fair sign, all mutually independent. Read at $x$ the sign of the highest-priority site in the periodic sup-norm ball of integer radius $L$ about $x$. Ties have probability zero. Repeat this field identically at all times, use $W=0$ and no cutoff dependence. The law is translation invariant and invariant under a common sign flip. Time reflection gives a nonnegative form since the configuration is constant in time. No spatial reflection positivity is needed here.

Take $L\to\infty$ and $L=o(M)$. For any fixed list at offsets of norm at most $a$, the intersection of the search balls contains the radius $L-a$ ball and their union lies in the radius $L+a$ ball for large $M$. The maximizer on the union is uniformly distributed there, so with probability at least $((2L-2a+1)/(2L+2a+1))^3$ all slots read one common sign. Thus all fixed sublists converge to the same mixed table.

Join labels whose spatial distance is at most $2L$. Distinct components depend on disjoint independent data. In a disconnected graph the generating polynomial factors across components, hence the full mixed log coefficient vanishes. A connected graph forces all followers within $2(k-1)L$ of the root along a simple path. The finitely many terms of the degree-$k$ cumulant are bounded by a constant depending only on $k$, since every moment has modulus at most one. The full absolute sum is therefore $O_k((1+L)^D)$, giving zero limiting density. For any proposed divergent rate $b(M)$ take $L=\lfloor\min(\sqrt M,b(M)^{1/(2D)})\rfloor$ on the tail. The sum is then $o(b(M))$. This check concerns implications of fixed-list convergence and translation invariance alone.

Neither construction models the interacting gauge trajectory. A result for $R$ proportional to $H_i$ would require additional information such as a small average of the finite moment errors on those moving windows. A prescribed diagonal in $i,j$ likewise requires proof that it clears the inner thresholds.
