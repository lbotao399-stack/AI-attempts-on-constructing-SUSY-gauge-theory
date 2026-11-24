# The local axial scalar after exact integration of a family of Wilson links

Human operator Li Botao. Calculation by OpenAI Codex. In the original thermal Wilson–Majorana action on an even cubic torus retain every original gluino and its sources. Integrate the positive spatial links in direction 1 starting at sites with even sum of their other three coordinates. There are $V/2$ such links for $V$ fine sites. No plaquette contains two selected bonds. In the resulting actual action, write the quadratic Wilson hopping as the covariant difference with its own extracted real hopping weight. The residual diagonal term is a local gauge-invariant axial-breaking scalar. Denote its site average in fine Dirac units by $\delta m$. For $g^2=K/\log N$, $\beta=4/g^2$, and any fixed $b$ strictly inside the [five-mode threshold](five_mode_link_window.md), the full signed physical marginal at $-b/\beta\le m\le1/2592$ gives
$$
 \langle\delta m\rangle_m=\frac1{3\beta}+\frac1{12\beta^2}+o(\beta^{-2})
 =\frac{g^2}{12}+\frac{g^4}{192}+o(g^4).
 \tag{1}
$$

## Exact source action on every exterior

For a selected directed bond $e$, each of its six oriented three-link staples $S_i$ transports between the same two endpoints as $U_e$. Let $t_e=\beta|\sum_i S_i|$ in the real four-dimensional unit-quaternion representation, with counting over its six staples. For $t_e>0$ let $Q_e$ be the normalized sum. The original Wilson factor seen by this bond is a constant times $\exp[t_e\operatorname{Re}(U_eQ_e^{-1})]$. Condition on the unintegrated gauge field **before** doing any Grassmann integral. All selected integrals then factor, since each plaquette contains at most one selected bond and their even hopping polynomials commute, including when two share a site. Their normalized bodies are positive. Their nilpotent logarithms retain every induced exterior degree and the original integration identity holds coefficientwise.

The degree-two part of each logarithm integrates its forward and reverse Wilson hops linearly. Centrality gives
$$
 \mathbb E_e\operatorname{Ad} U_e=\kappa(t_e)\operatorname{Ad}Q_e,
 \qquad \kappa(t)=I_3(t)/I_1(t),\quad \kappa(0)=0.
$$
Here $I_j$ is the modified Bessel function of integer order. With $U_eQ_e^{-1}$ of angle $\theta$, the normalized Haar radial measure is $(2/\pi)\sin^2\theta\,d\theta$ and the adjoint character is $\sin(3\theta)/\sin\theta$. Its integral against the Wilson factor, divided by three, is $2I_3(t)/t$, while the scalar integral is $2I_1(t)/t$. For an arbitrary unnormalized complementary source tensor, the [five Fourier modes](five_mode_link_window.md) on every one-parameter subgroup also restrict its full group content to integer spins zero, one and two: the center acts trivially and the highest Fourier weight in any nonzero spin-$j$ matrix coefficient can be detected after independent left and right rotations. Thus each such component is integrated by the exact multiplier $I_{2j+1}(t)/I_1(t)$ and evaluation at $Q_e$. At $t=0$ the nonconstant spins have multiplier zero.

In the quadratic Wilson scalar an unselected bond contributes half its covariant squared first difference, in the original normalization. The scalar associated to a selected bond has the same unit diagonal at both ends and forward and reverse transports multiplied by $\kappa(t_e)$. Rewriting it as $\kappa(t_e)$ times the covariant squared difference using $Q_e$ leaves $(1-\kappa(t_e))/2$ on the Dirac diagonal at **each** endpoint. This prescription defines the split also at zero staple by dropping its zero weighted difference. The gamma-matrix hopping is simply the original centered hopping with the same weight. Thus with $P(x)=\bar\lambda(x)\gamma_5\lambda(x)/2$ this local residual contributes exactly $2\delta m(x)P(x)$ to the site axial Ward variation, with $\delta m(x)$ the sum of the stated endpoint coefficients. Since the original site rotation is linear on the retained gluinos, every term of higher degree in the exact logarithm has Ward variation of the same higher degree. Its subsequent contractions are kept by the original integrated law. This extracts a part of the quadratic breaking under a specified difference decomposition; the coefficient of the raw Dirac diagonal remains $m+4$.

Summing over endpoints gives $\delta m=V^{-1}\sum_{e\ {\rm selected\ bonds}}(1-\kappa(t_e))$. The recurrence $I_1-I_3=4 I_2/t$ yields its exact flat-exterior value $I_2(6\beta)/(3\beta I_1(6\beta))$, also a pointwise lower bound on every exterior. In fact $t_e\le6\beta$ and $\kappa=(I_3/I_2)(I_2/I_1)$ is increasing. Each successive ratio $I_{j+1}/I_j$ is the expectation of $s$ in the density proportional to $e^{ts}(1-s^2)^{j-1/2}$ on $[-1,1]$, as follows by integration by parts, with derivative equal to its variance. The bound holds independently of any Pfaffian orientation.

## Signed expectation of the staple strength

Insert the original $U_e$ temporarily and set $U_e S_i^{-1}=q_iI-i\sigma_j v_i^j$; all six loops are oriented to start along the positive bond at its common root. Then $t_e=\beta |\sum_i U_e S_i^{-1}|$ since common unit-quaternion multiplication and inversion preserve the real Euclidean norm of the sum. Set $A=\sum_i(1-q_i)$ and $v=\sum_i v_i$, with both sums over the six incident faces. These give the exact identity
$$
 t_e=\beta\sqrt{(6-A)^2+|v|^2}.
$$
By the [rooted curvature and absolute exponential moments](rooted_plaquette_reflection.md), all moments of $\beta A$ remain bounded in absolute variation and the event $A>1$ has absolute measure at most $C e^{-c\beta}$. These conclusions persist in the stated enlarged interval. Indeed the [local Pfaffian force proof](local_pfaffian_force.md) uses only its good gap, exceptional source bound and diagonal heat majorant: with $H_0>D_N I$ and $m\ge-b/\beta$, one has $H_0+m\ge c_b(H_0+D_N I)$ and $VD_N\ge1$ for sufficiently large $N$. Its same site-block inverse estimate and exceptional fixed-minor bound give a uniform integrated link derivative. The [new exceptional mass and seam comparison](five_mode_link_window.md) beat every fixed inverse power of $N$. The lattice Schwinger–Dyson equation, transfer removal of the constant mode and absolute exponential moment proof thus apply with exactly their original Maxwell covariance.

On $A\le1$, one has $|v|^2\le12A$ and $t_e\ge5\beta$. Taylor's theorem gives $6\beta-t_e=\beta A-\beta|v|^2/12+O(\beta A^2)$ with a uniform constant. The exponentially small complement costs $o(1)$ even after multiplication by any fixed power of $\beta$. Each face has $\langle\beta(1-q_i)\rangle\to3/4$. The incidence signs of the six reoriented planes are exactly those of $d\mathbf 1_e$, where $d$ is the oriented lattice coboundary and $\mathbf 1_e$ the unit one-cochain at the marked bond. Thus each color component of $\sqrt\beta v$ has limiting variance $\|\Pi d\mathbf 1_e\|^2=\|d\mathbf 1_e\|^2=6$, since $\Pi$ projects onto exact two-cochains and the bond has six distinct faces. These covariances are computed in the common root frame, before taking the color scalar. In particular
$$
 \lim \langle6\beta-t_e\rangle_m=6\cdot\frac34-\frac{3\cdot6}{12}=3.
$$
The second absolute moment of $6\beta-t_e$ stays bounded since $0\le6\beta-t_e\le\beta A$. The marginal of unintegrated links in this expectation is exactly the signed one obtained after both the conditional gauge integration and the full Grassmann integration; this use of a function of the exterior commutes with reinstating the selected bond.

For $t\ge5\beta$, $I_2(t)/I_1(t)=1-3/(2t)+O(t^{-2})$. For example use the preceding $j=1$ integral with $s=1-y/t$, whose density is proportional to $e^{-y}y^{1/2}(1-y/(2t))^{1/2}$ on $[0,2t]$. Its first moment is $3/2+O(t^{-1})$ by expansion up to $y=t$ and the exponential tail. The above moment bounds justify expanding around $6\beta$ on $A\le1$; elsewhere $0\le1-\kappa\le1$. Translation invariance, and the $V/2$ selected bonds, give
$$
 \begin{aligned}
 \langle\delta m\rangle_m
 &=\tfrac12\left\langle\frac4{t_e}-\frac6{t_e^2}\right\rangle_{m,A\le1}+O(\beta^{-3})+O(e^{-c\beta})\\
 &=\frac1{3\beta}+
 \frac{2\langle6\beta-t_e\rangle_m-3}{36\beta^2}+O(\beta^{-3})+O(e^{-c\beta}).
 \end{aligned}
$$
The restricted bracket in the first line includes the indicator without renormalizing. This proves (1); on a strictly flat exterior the second coefficient is $-1/12$. The signed expectation in (1) is the scalar of this actual partial-link integration. Integrating the remaining links and contracting the induced interactions contribute to the full two-source Ward mass and its critical zero.
