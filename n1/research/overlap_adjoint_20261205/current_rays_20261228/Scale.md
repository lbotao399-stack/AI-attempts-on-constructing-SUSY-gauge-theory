# Two products fix the curl coefficient

Under the field assumptions and with the choices of [Incoming §1](Incoming.md#1-a-rank-comparison-at-two-different-scales), take any fixed cutoff $L\ge8$ and pass to the single associated grades there. With ordinary derivatives and $C=p_2J_1-p_1J_2$, we have
$$
                       \lim_l\frac{\gamma_l}{\alpha_l}=2.           \tag{D1}
$$
This determines the quotient left open in [Product §1](../reduced_differential_20261228/Product.md#1-the-shell-transfers-the-curl-lower-bound-before-division). It also gives zero physical cohomology in the opposite-spin scalar at $N=8,r=1$, i.e. $\beta=12$, $n=7/2$, $w=17/2$, charge $-1\bmod 4$. The normalization uses just the two lists $B^2$ and $J_1p_2B-J_2p_1B$ in addition to the generator comparisons. No relative free-shell sign has to be inferred from one kernel acting on different receiving letters.

## 1. A constraint from two adjacent ranks

Fix $N$ and an opposite-spin isotypic component. On the free survivors $A_r$ let $t_{l,r}$ be the grade of the reduced differential from length $r$ to $r+1$, and let $s_l=-\zeta_l$. Suppress the length on maps when unambiguous. [First](../reduced_differential_20261228/First.md) and [Incoming (I3)–(I5)](Incoming.md#1-a-rank-comparison-at-two-different-scales) give
$$
 t_l^2=0,\qquad t_l/s_l\to\delta,\qquad
 \alpha_l/s_l\to0,\qquad
 V_l(F)\to EF,\qquad t_l V_l(F)/\alpha_l\to E D_\rho F .
$$
Here $E$ means evaluation in the color algebra, $D_\rho$ acts on formal lists, and for now $\rho=\lim\gamma_l/\alpha_l$ is only known to be nonzero. Take the highest-grade projection of the product lifts. One can also project both limits to the chosen spin since $t_l$ is equivariant. This use of products requires the separated comparison, with all the hypotheses of First, including its November inputs.

Put $Z_r=\ker\delta_r$, $B_r=\operatorname{im}\delta_{r-1}$ and $H_r=Z_r/B_r$. The subscript on $B_r$ distinguishes a boundary space from the field $B$. Suppose the variations $[ED_\rho F]$ from length $r-1$ span $H_r$. Then every length $r$ list $G$ has
$$
                          [E D_\rho G]=0\quad\text{in }H_{r+1}.   \tag{D2}
$$
In fact, the incoming columns divided by $s_l$ and $\alpha_l$ give at least $\dim B_r+\dim H_r$ independent boundaries, by taking a basis of the former space and lifting a basis of the quotient. The outgoing columns divided by $s_l$ have limiting rank $\dim B_{r+1}$. These two lower bounds already sum to $\dim A_r$, and square zero bounds the sum of the actual ranks by this number. This proves vanishing at $r$. If (D2) failed, the extra column $t_lV_l(G)/\alpha_l$ would increase the outgoing lower bound by one. The reasoning uses convergence of the **images** of the columns. It does not require a rate for $V_l(G)-EG$.

## 2. The scalar source

At $N=8,r=1$ the scalar first cohomology is exactly $\mathbb C [BC]$. Here and below $h$ is the even count and $j$ the derivative order. Restriction $R$ to one common color axis is injective in length one by [Excess (X2)](Excess.md). Since $j=8-2h$, only $h=1,3$ are possible after simultaneous sign invariance.

* At $h=1,j=6$ the sole possible scalar cochain up to scale is the invariant pairing of the third derivatives of $c$ and $b$. Indeed their two orders must agree, and both color and derivative pairings are unique. Its differential is nonzero. In the term $c_{(3,0)}\cdot b_{(0,3)}$ varying the odd jet produces $3[c_{(1,0)},c_{(2,0)}]\cdot b_{(0,3)}$, up to the common nonzero scalar. No other summand produces that monomial, and varying the even factor would retain an odd jet of order three.
* At $h=3,j=2$ the axis scalar can only pair a first odd derivative with a first even derivative, leaving two undifferentiated even factors. It is realized by $BC$. Indeed on the axis put $c_A=e x_A$, $b_A=e t_A$, $e\cdot e=1$ and $t=t_0$. Then $R(BC)=t^2(x_1 t_2-x_2t_1)$ is nonzero. A single second derivative cannot be a scalar.

Now $D_\rho(B^2)=2\rho BC$. This exhausts the scalar first group, so §1 proves the asserted physical vanishing and forces (D2).

## 3. The second product

Take the length-one scalar list $G=J_1p_2B-J_2p_1B$. Write $S=x_1x_2$ on the axis. With the odd Leibniz rule we get
$$
\begin{aligned}
 R E D_\rho G
  &= 2t\big((p_1 S)t_2-(p_2 S)t_1\big)
                  -\rho\,t(x_1p_2 C-x_2p_1 C)\\
  &= (2-\rho)t\big((p_1 S)t_2-(p_2 S)t_1\big).
\end{aligned}
$$
In the second equality $C=x_1t_2-x_2t_1$. The two terms with $t_{12}$ cancel by anticommutation and those with $x_i^2$ vanish. The coefficient of $t\,x_{11}x_2\,t_2$ in the indicated order is $2-\rho$. Restriction kills every first boundary. Therefore (D2) proves (D1). In the notation of Product this also gives $u=-2v$ for the two limiting shell entries used there.

## 4. What a limiting graph retains

Here is a more general version of the rank test which keeps track of relations between evaluated lists. It will also distinguish two possible meanings of survival. Take simultaneous subsequential limits $\Gamma_r$ of the graphs of $t_{l,r}/\alpha_l$ in $A_r\oplus A_{r+1}$. Existence follows by compactness of the finite Grassmannians. We have
$$
 B_r\oplus B_{r+1}\subset\Gamma_r\subset Z_r\oplus Z_{r+1}.
$$
Indeed $(t_{l,r-1}a/s_l,0)$ and $(\alpha_l b/s_l,t_{l,r}b/s_l)$ are graph vectors. For the other inclusion approximate a point of the limiting graph by converging graph vectors, apply $t_l/s_l$ to each coordinate and use square zero. After quotienting by both boundary spaces one obtains a linear relation $L_r\subset H_r\oplus H_{r+1}$ with
$$
 \dim L_r=\dim H_r,\qquad
 \operatorname{im} L_{r-1}\subset\ker L_r,\qquad
 \dim L_r(0)=\operatorname{codim}_{H_r}\operatorname{dom} L_r.      \tag{D3}
$$
The image and the domain are coordinate projections. The kernel consists of $x$ with $(x,0)\in L_r$ and $L_r(0)$ consists of $y$ with $(0,y)\in L_r$. The inclusion follows because the second coordinate of each actual graph vector is killed by the next map. The equalities follow by dimensions and projection to the first coordinate.

In particular $L_r$ contains $([EF],[ED_2F])$ for every length $r$ list. Thus the span of variations of *all* lists representing zero in $H_r$ has dimension at most the codimension of the evaluated products in $H_r$. If these products generate, the limiting relation is a unique map with the displayed values, independent of subsequence. If generation holds on adjacent lengths, the resulting maps compose to zero.

Even if $L_r$ is a graph, $\ker L_r/\operatorname{im}L_{r-1}$ can still overestimate the physical answer. For example, a map between two lines with nonzero coefficient $\alpha_l^2$ has vanishing limiting map at scale $\alpha_l\to0$ and is an isomorphism at each level. This is why (D1) determines a normalization and does not by itself justify identifying a second comparison with physical cohomology.
