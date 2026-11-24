# A two-sided inverse comparison for the signed hopping susceptibility

OpenAI Codex, Wilson reviewer for Li Botao. Use the original signed Cartan hopping Hessian, its common ordered-coordinate root, smooth compactly supported real one-form $A$, thermal cubic periods $N$, $g^2=K/\log N$, $-d_0/2\le m\le1/2592$ and $|m|\le C_0g^2$ of the [quantitative one-sided comparison](quantitative_hopping_scale_interval.md). That comparison passes: appending one coordinate step to an ordered tree path and sliding it through each later coordinate segment costs at most the sum of their lengths, including negative steps. The reversed tree path cancels after this slide. The positive scalar inverse costs $h(b^3+b^4/(N^2\sqrt{d_0}))$ in its quadratic-form norm for a row of size $h$ on a radius-$b$ ball, by the low/high Fourier split and the retained periodic zero mode. The product of two entry errors requires the quadratic loss $gR^6$ there. A second application of the inverse identity on the **other** endpoint yields the stronger uniform interval
$$
 |Q_N(R;A)-Q_\infty(R;A)|
 \le C_{A,K,C_0}\big(gR^3+g^2R^6\big)+o(1),
 \qquad 1\le R\le g^{-1/3}.                                        \tag{1}
$$
In particular for $R=\lfloor g^{-1/3}\rfloor$ the signed susceptibility is
$$
 {\log\log N\over36\pi^2}\int_{\mathbb R^4}
 \sum_{\substack{\mu<\nu\\\mathrm{coordinate\ planes}}}
 (\partial_\mu A_\nu-\partial_\nu A_\mu)^2\,d^4x+O_{A,K,C_0}(1).
$$
For $R\to\infty$, $R=o(g^{-1/3})$, each fixed-ratio step has the full free finite-step limit from the microscopic Hessian. The exact Haar source identity transfers both claims to the Wilson plaquette-force Hessian. The physical fraction $\log R/\log N$ still tends to zero.

On the positive good set put $D=D_W(U,m)$ in the specified common rooted frame and $G=D^{-1}$. Use the normalized absolute gauge law for moment bounds. Every face chord has $L^4$ norm at most $Cg$ by the [one-face exponential moment](rooted_plaquette_reflection.md). Thus the same single-step tree filling gives $\|\operatorname{Ad}U'_e-I\|_{L^4}\le Cg(1+|y|)$ about that root at the site $y$. Put $L=\lceil g^{-1/2}\rceil$. Use a row $F_x$ and column $F_w$ of the free massless inverse, each multiplied by its smooth radius-$L$ cutoff about its own endpoint. Both are deterministic in the chosen common frame. For a spin-color component write $e_x^*$ and $e_w$ for its site delta row and column and put
$$
 E_x=e_x^*-F_xD,\qquad E_w=e_w-DF_w .
$$
At $|x|,|w|\le C_A R+2$ the two-sided identity is
$$
 G(x,w)=G_0(x-w)+E_xF_w+E_xG E_w .                                 \tag{2}
$$
Indeed $e_x^*G=F_x+E_xG$ and $G e_w=F_w+G E_w$; for large $N$ the separation here is less than $L$.

In the [scalar form domination](local_pfaffian_force.md), both ends of the exact middle term can be random. With sitewise absolute norms and the scalar inverse $H=(H_{\rm sc}+d_0)^{-1}$ one has $|E_xG E_w|\le C\|\,|E_x|\,\|_H\|\,|E_w|\,\|_H$ on the good set. The $L^4$ probability norm of each form norm is bounded by the same form norm of the pointwise $L^4$ envelopes: expand its square, use the nonnegative entries of $H$, Minkowski in probability $L^2$ and Hölder on the two sitewise factors. The cutoff commutator has envelope $CL^{-4}$ on its annulus. On an interior annulus of radius $b$ about either endpoint the remaining envelope is $C(1+b)^{-3}[g(1+R+b)+|m|]$. Apply the ball-form bound above and sum dyadic form norms to obtain for each end
$$
 C[L^{-1}+gL+(g(1+R)+|m|)\log(2L)]\le C_{A,C_0}\sqrt g
 \quad (R\le g^{-1/3}).
$$
The term from the scalar constant mode is absorbed since $L/(N^2\sqrt{d_0})\to0$. Hölder therefore bounds $1_{\rm good}E_xG E_w$ in $L^2$ by $C g$.

For $E_xF_w$ the cutoff commutator annulus is at distance at least $L/2$ from $w$, and its absolute sum costs $CL^{-4}L^4L^{-3}=CL^{-3}$. In the interior sum, write $s=|x-w|$. For exponents $(a,b)=(3,3),(2,3)$ the lattice convolution of $(1+|y-x|)^{-a}$ with $(1+|y-w|)^{-b}$ is bounded by $C(1+s)^{4-a-b}$. Split at the two radius-$s/2$ balls, the remaining radius-$2s$ region, and dyadic outer shells; $a,b<4<a+b$ gives these bounds, including $s\le2$ by direct summability. Inserting the pointwise envelope of $E_x$ and the deterministic $F_w$ gives
$$
 \|1_{\rm good}(G(x,w)-G_0(x-w))\|_2
 \le C_{A,C_0}g\left[1+{R\over(1+s)^2}\right].                    \tag{3}
$$
The term $g/(1+s)$ and $L^{-3}$ have been absorbed. Multiplying a cross entry by either original marked transport preserves (3): the difference against its flat value costs at most $Cg(1+R)(1+s)^{-3}$ in $L^2$ by the tree estimate, and the transport itself is orthogonal.

The individual conditional one-link color trace has $L^2$ norm at most $Cg$ on the good set, uniformly anywhere in the marked region. To see this, re-root the local inverse comparison **for that trace alone** at the positive endpoint of its link and apply (3) with a fixed radius. The original external generator in this auxiliary frame is a conjugate of the prescribed traceless generator, with uniformly bounded components. The flat one-link color trace vanishes for each such generator separately. Expand it in a fixed three-color basis and bound the three errors by (3). Both directions of the differentiated hopping are included. This argument never changes the common root in the physical definition of the observable.

For the original two-link bubble use the common root throughout. Both cross free entries cost $C(1+s)^{-3}$, while their errors obey (3). The good-set integrated error is bounded by
$$
 C\left\{g(1+s)^{-3}[1+R(1+s)^{-2}]
           +g^2[1+R(1+s)^{-2}]^2\right\}.
$$
The product of the two one-link traces costs $Cg^2$ by the separate auxiliary estimates, without an independence assumption. The coincident second hopping derivative has the same order-$g(1+R)$ bound from (3), sufficient here. The exceptional two- and four-row minors satisfy the original $C\varepsilon d_0^{-2}$ estimate with their bounded random color coefficients, using the absolute comass before integration. There are $O_A(R^4)$ link positions with source coefficients of absolute size at most $C_A/R$. For a sum over displacements of length at most $C_A R$, powers $(1+s)^{-3},(1+s)^{-5},(1+s)^{-4}$ have sums bounded by $C_A R,C_A,C_A\log(2R)$ respectively. Squaring the last bracket above costs at most $2[1+R^2(1+s)^{-4}]$. After both source coefficients the integrated errors are at most
$$
 C_A\{gR^3+g^2R^6+g^2R^4\log(2R)\}+o(1).
$$
The last displayed nonexceptional term is bounded by a constant times $g^2R^6$ for $R\ge1$, proving (1). The coefficient of the accumulated logarithm uses $\log(g^{-1/3})=(\log\log N-\log K)/6$ and the [complete free coefficient](uv_hopping_full_susceptibility.md) $1/(6\pi^2)$.
