# Second fermion gap at prescribed outgoing temporal holonomies

Issues 112 and 149, task 27, Wilson–Majorana B08. Li Botao, human operator. OpenAI Codex, calculation on 145bb671ee9cf61568a4d5d283f6b676827a3a35. Fix the fine connection $U$ on a cubic torus of side $N=9n$. Use two original ratio-three October steps with effective noise stiffnesses $z_1,z_2\ge0$ and the original branch hypotheses. Let $T$ prescribe the ordered fundamental products around the $n^3$ temporal cycles of the final field, rooted at time zero. Integrate the final spatial links and all individual temporal links at these prescribed products.

For every $U,T$, every $-1/2592\le m\le0$ and every $0\le z_1\le91/25$, the original intermediate Schur operator $L_2$ satisfies
$$
 \mathbb E[\operatorname{Re}L_2\mid U,T]\succeq I/3200
 \tag{1}
$$
on all final sides $n$ at or above the indicated thresholds. Here $J$ is the convolution order of the second October step. Each stiffness range includes its upper endpoint.

| $z_2$ at most | $n$ for $J=4$ | $n$ for any allowed $J$ |
|---:|---:|---:|
| $91/25$ | $33$ | $40$ |
| $4$ | $37$ | $45$ |
| $8$ | $77$ | $106$ |
| $16$ | $158$ | $244$ |

At $z_2=0$ (1) holds for every $n$. At each fixed $J$ the sufficient stiffness range in (4) below grows linearly with $n$.

**One intermediate cell.** On a centered $3^4$ intermediate cell $C$, let $G_U$ be the unrestricted mean of its block of $Q_2(V)^*Q_2(V)$ at fine input $U$, where $V$ is the first outgoing connection. The second fermion average $Q_2(V)$ has row entries equal to mean shortest-path transports divided by nine. Cauchy–Schwarz on its 81 sites gives $0\preceq Q_2(V)^*Q_2(V)|_C\preceq I$. The full Gram is block diagonal over these disjoint cells. The remaining term of $L_2=D_1(U)+Q_2(V)^*Q_2(V)$ is fixed throughout the conditioning. [Physical Schur identity](rough_fixed_input_review.md)

Realize the first site tags by independent uniforms and the first bond tags by independent uniforms conditional on their endpoint frames. Use the original independent central noises. At the second step use fresh independent uniforms for its site and bond tag selections, with the same uniform at a site for every edge using its frame. For the cell calculation fix everything except the first site uniforms in $C$ and the first bond uniforms and noises on its internal edges. Before observing $T$ these free variables have their original product law. They determine the whole cell Gram, whose conditional mean given the fixed variables is exactly $G_U$. Varying them changes a first outgoing link only if at least one endpoint belongs to $C$. This includes links crossing the cell boundary through a shared first frame. [October frame, connector and tag laws][block]

At fixed first history and second tag uniforms, integrate the second noises. Each temporal cycle contributes the translated $n$-fold Haar convolution $K_{z_2}^{*n}$ of the normalized density proportional to $\exp(z_2\,\operatorname{tr}_{\mathbf2}(g)/2)$. Independent central noises may be moved through the fixed predictions by conjugation in their original order. Distinct temporal cycles use disjoint noises. Thus the likelihood of $T$ is the product of these translated densities. Every factor is strictly positive and continuous in its prescribed product. This supplies a conditional mean for every $T$, directly at fixed $U$. [Cycle integral](observed_temporal_holonomies.md)

The second frame patch has radius $3(J+3)$ in intermediate lattice units. Every path in its score, axial test and frame construction stays inside the patch. Uniqueness on the minimizing branch makes its selected frame local even when a choice function is used. The three temporal connector edges retain the same transverse coordinates as their offsets. Thus if a cycle prediction changes when the free variables vary, the transverse embedded cycle root is within $3(J+3)+1$ in each spatial coordinate of the cell center. All bonds read by the prediction have both transverse endpoints inside its transverse patch, and each changed bond touches $C$. An interval of $6(J+3)+3$ consecutive integers contains at most $2J+7$ points of the step-three lattice. Periodic projection can only identify roots. At most $h=\min(n,2J+7)^3$ cycle factors can change. All other factors cancel between conditional numerator and denominator with the fixed variables held constant. [Patch radius and branch tests][patch]

Let $r$ denote the maximum of $K_{z_2}^{*n}$ divided by its minimum. On the remaining factors the ratio of upper to lower likelihood is at most $r^h$. At fixed exterior variables divide their weighted cell Gram by their mean likelihood and then average with the actual posterior exterior law. This gives
$$
 r^{-h}G_U\ \preceq\
 \mathbb E[Q_2(V)^*Q_2(V)|_C\mid U,T]\ \preceq\ r^hG_U .
 \tag{2}
$$
There is also a direct operator-norm comparison. If the remaining likelihood ranges from $a$ to $b$ with mean $v$, convexity gives $\mathbb E(W-v)_+\le(v-a)(b-v)/(b-a)$ for that likelihood $W$. For every unit vector the cell Gram has quadratic form in $[0,1]$. The change of its mean is at most $\mathbb E(W-v)_+/v$, maximized at $v=\sqrt{ab}$. Equal endpoints give zero change. Taking the supremum over vectors and cells yields the dimension-independent bound
$$
 \big\|\mathbb E[\operatorname{Re}L_2\mid U,T]-
             \mathbb E[\operatorname{Re}L_2\mid U]\big\|
 \le \frac{r^{h/2}-1}{r^{h/2}+1}.
 \tag{3}
$$

**Constants for (1).** With $I_j$ the modified Bessel function of integer order $j$, put $x=(I_2(z_2)/I_1(z_2))^n$ for $z_2>0$, and $x=0$ at zero. The ratios $I_{j+1}/I_j$ decrease in $j\ge1$. Indeed their derivatives are $1-(2j+1)(I_{j+1}/I_j)/z-(I_{j+1}/I_j)^2$ and their slopes at zero are $1/(2j+2)$. At a positive first contact with the preceding ratio the derivative difference would be strictly negative. The first ratio increases with $z$ by its integral representation as the mean under an exponential tilt. The [cycle character expansion](terminal_cycle_sources.md) therefore gives
$$
 \|K_{z_2}^{*n}-1\|_\infty\le D_n=\frac{1+x}{(1-x)^3}-1.
$$
If $2hD_n\le7/1000$, then $r^{-h}\ge[(1-D_n)/(1+D_n)]^h\ge1-2hD_n\ge993/1000$. Insert (2) into the [five-shell Neumann argument](full_cap_noise_gap.md) by multiplying each $g_k$ there by $993/1000$ before completing the intermediate square. At $s=1/3200$, $I_3(z_1)/I_1(z_1)\le9627/31250$ and $m=-1/2592$, the constant trial state leaves the strictly positive fine margin
$$
 m+\bar\tau-\operatorname{Var}(\tau)/(e_2-\bar\tau)>186/10^9 .
$$
Here $\bar\tau$ and $\operatorname{Var}(\tau)$ are the mean and variance of the resulting nine-cell potential on the normalized constant, and $e_2$ is the certified second-eigenvalue floor. The original Schur substitution proves (1) throughout the cap. The table follows from positive Bessel-series enclosures and integer fractions. Beyond each listed threshold $D_{n+1}\le(I_2/I_1)D_n$ by its positive series. For the unrestricted $J$ column the factor $(1+1/n)^3 I_2/I_1$ is already below one at the threshold. [Exact finite checks](check_observed_cell_gap.py)

The ratio bound $I_2/I_1\le\exp[-\operatorname{arsinh}(3/(2z_2))]$ gives a growing range directly. In fact
$$
 0<z_2\le\frac{3}{2\sinh(\log(2048h)/n)}
 \quad\Longrightarrow\quad
 x\le(2048h)^{-1},\qquad 2hD_n\le 10/2048<7/1000 .
 \tag{4}
$$
The middle estimate uses $D_n\le5x$ on $0\le x\le1/16$, by its positive series at $1/16$. For fixed $J$, the upper endpoint of (4) divided by $n$ tends to $3/[2\log(2048(2J+7)^3)]$.

**The $1/72$ test.** For $z_1\ge91/25$ and central fine plaquettes, the unrestricted joint Neumann form on each cell dominates $(33/2048)\|y\|^2$ for any intermediate vector $y$ and fine vector. Dropping the entire Gram leaves at least $-3\|y\|^2/2591$ throughout the same mass cap. By (2) the observed form dominates the convex combination of these two forms, with first weight $r^{-h}$. Thus $r^{-h}\ge7/8$ gives a floor strictly above $1/72$ on central fields. On a cell meeting the folded small-curvature inequalities of (4) in the [local Neumann proof](neumann_gap_patch.md), the unrestricted floor is $193/12288$. Weight $r^{-h}\ge9/10$ then suffices for $1/72$. The number of observed eigenvalues at most $1/72$ is bounded by the total intermediate spin-color dimension of the cells failing that local test, by the original direct-sum comparison at the physical first lift. The all-field claim in (1) concerns the gap of the conditional mean. The physical B08 endpoint sign still requires the full signed two-source Ward product.

[block]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Block.lean#L30-L74
[patch]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/Patch.lean#L50-L211
