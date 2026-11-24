# Complete gluino hopping susceptibility and its finite change of scale

In the original signed thermal Wilson–Majorana theory take $g_N^2=K/\log N$, $K>0$, and $m_N\to0$ in the [microscopic signed window](joint_microscopic_gluino_curvature.md). Let $A$ be a smooth compactly supported real one-form on $\mathbb R^4$. Use the four orthonormal lattice directions as its coordinate frame. On the positive link $e=(x,x+\hat\mu)$ insert the external real coefficient
$$
 b_e=R^{-1}A_\mu((x+\hat\mu/2)/R).
$$
Parallel transport the fixed fundamental generator $-i\sigma_3/2$ from one root to $x$ by the original links along a fixed coordinate tree; denote its transported adjoint generator by $T_x$. Thus $\operatorname{tr}_{\rm ad} T_x^2=-2$. Replace the adjoint link in the Wilson **fermion hopping term** by $e^{s b_e T_x}\operatorname{Ad}U_e$ and use its inverse for the reverse hop. The spatial and temporal hopping directions are all included with the original seam sign. Keep the original Wilson gauge weight and the tree transports at $s=0$ when taking derivatives. Write $Z_N(s;b)$ for this original compact integral and $Q_N(R;A)=-\partial_s^2\log Z_N(s;b)|_{s=0}$. A global rotation of the common root reverses this generator, giving $Z'_N(0;b)=0$ exactly.

There is one $L_N\to\infty$, $L_N\le\sqrt N$, such that for all $R=R_N\to\infty$ and $2R\le L_N$,
$$
 Q_N(2R;A)-Q_N(R;A)\longrightarrow
 \frac{\log2}{6\pi^2}\int_{\mathbb R^4}
     \sum_{\substack{\mu<\nu\\ {\rm coordinate\ planes}}}
        (\partial_\mu A_\nu-\partial_\nu A_\mu)^2\,d^4x .           \tag{1}
$$
The absolute susceptibility obeys the same formula with $Q_N(2R;A)-Q_N(R;A)$ replaced by $Q_N(R;A)/\log R$ and $\log2$ by one. Replacing 2 by any fixed $\rho>0$ gives $\log\rho$ with both scales in the common range. The result includes all two-field and four-field source terms, the full coincident-link seagull, and the original oriented normalization. Its scale $R/N$ tends to zero.

**Actual source at a finite cutoff.** At fixed $R$ the Hessian differentiates a finite list of hopped links. A first derivative of the Berezin quadratic form gives a two-gluino insertion; the product of two first derivatives gives a four-field insertion with its Grassmann order intact. The second derivative of the same edge gives the original two-field insertion with $T_x^2$. Distinct independent edge parameters have zero second derivative of the Dirac matrix. These identities are polynomial in the compact gauge variables and the integrated complementary minors, including singular backgrounds. The fixed-offset signed microscopic theorem for every finite list of gluinos in the common rooted patch applies to all these entries. In this frame the finite transports and $\operatorname{Ad}U_e$ converge to their flat values, including in the exceptional-field bounds of that theorem. The limiting susceptibility is the translation-invariant infinite-lattice free massless Wilson Hessian $Q_\infty(R;A)$. This argument differentiates the full compact integral; a calculation keeping only the configurationwise log-Pfaffian bubble need not give its Hessian. Include every pair of oriented links in $[-j^2,j^2]^4$ and choose increasing $N_j\ge j^2$ beyond which all their Hessian coefficients differ from the free coefficients by at most $e^{-j^2}$. Set $L_N=\max\{j:N_j\le N\}$. The support of any fixed $A$ and every $R\le L_N$ then lie in this common box eventually. The total error for fixed $A$ is $o(1)$ uniformly for these $R\ge1$, since the number and weights of the link pairs grow at most polynomially in $L_N$.

**Free Hessian and its sign.** Let $H_{\mu\nu}(z)$ be the free Hessian of minus the logarithm, at centers of positive links in directions $\mu,\nu$ with displacement $z$. Such $z$ belong to an integer lattice translated by the fixed half-difference of these unit vectors. At flat links the forward and reverse matrix entries of the first derivative at $e$ are $-(I-\gamma_\mu)T/2$ and $(I+\gamma_\mu)T/2$, respectively, where $T=\operatorname{ad}(-i\sigma_3/2)$. Their coincident-coordinate vertex is $\gamma_\mu T$. The free Wilson inverse from the signed microscopic theorem has
$$
 G(z)=\frac{\gamma_\mu z^\mu}{2\pi^2|z|^4}+O(|z|^{-4}).
$$
The differentiated Pfaffian at two distinct links gives $+\tfrac12\operatorname{Tr}(G V_e G V_f)$ for the effective action, where $V_e$ is the complete two-entry vertex above. The disconnected product vanishes since $\operatorname{tr}_{\rm ad}T=0$. The minus sign between the two large-distance propagators, the adjoint trace $-2$, and the Euclidean spin trace $\operatorname{tr}(\gamma_\mu\gamma\cdot n\,\gamma_\nu\gamma\cdot n)=4(2n_\mu n_\nu-\delta_{\mu\nu})$ imply
$$
 H_{\mu\nu}(z)=-\frac{\delta_{\mu\nu}-2n_\mu n_\nu}{\pi^4|z|^6}
                       +O((1+|z|)^{-7}),\qquad n=z/|z|.            \tag{2}
$$
The fixed one-link shifts change the leading inverse by $O(|z|^{-4})$. The $1/2$ in the loop is the Majorana factor. At coincidence the real Wilson Hessian contains its exact seagull. Reflection of all four coordinates and the original hypercubic symmetries imply $H_{\mu\nu}(z)=H_{\mu\nu}(-z)$ and hypercubic covariance in link-center coordinates. Reflection reverses each oriented source as a one-form, leaving their product even.

**Contact cancellation.** Let $\widehat H(k)$ denote the Fourier transform with midpoint phases, $k\in[-\pi,\pi]^4$. The exact free background gauge identity, obtained by rotating fermions separately at each lattice site and transforming the external hopping links, gives
$$
  \widehat H_{\mu\nu}(k)\,2\sin(k^\nu/2)=0.                       \tag{3}
$$
The repeated direction uses the Euclidean metric. Explicitly the link phase of the gauge variation is the difference of its endpoint site phases, giving the sine at the link center. The subgroup generated by $T$ is abelian, so no first-derivative correction to this gauge transformation occurs. One can first differentiate on a thermal torus at positive Wilson mass, for which the finite matrix is invertible. Passing its coordinatewise local Ward identity first to infinite volume and then to zero positive mass follows by convergence of all fixed entries of $G$ and their products (the inverse bound at small momentum is $C/|k|$). Equation (2) makes $H$ absolutely summable. In (3) take $k$ along each axis and tend to zero. This proves $\widehat H(0)=0$ with the microscopic contact already included.

**Logarithmic and finite coefficients.** The Fourier multiplier has the uniform directional expansion, for one regulator-dependent real number $c_{\rm W}$,
$$
 \widehat H_{\mu\nu}(k)=
 (|k|^2\delta_{\mu\nu}-k_\mu k_\nu)
    \left[\frac1{6\pi^2}\log\frac1{|k|}+c_{\rm W}\right]+o(|k|^2).
 \tag{4}
$$
Here are details that retain the finite remainder needed for (1). Subtract the value at $k=0$ and use evenness, replacing the exponential by $\cos(k\cdot z)-1$. The remainder in (2) has finite second absolute moment in dimension four, so contributes a homogeneous quadratic polynomial plus $o(|k|^2)$ by dominated convergence. Multiply the displayed homogeneous kernel in (2) by a smooth radial cutoff vanishing near zero and equal to one outside radius two, and compare its lattice sum to its integral by partitioning $\mathbb R^4$ into unit cells centered on the translated lattice. This difference too is a homogeneous quadratic polynomial plus $o(|k|^2)$. Indeed the difference of the integrands at $z$ and at a point of its cell is bounded by $C|k|^2(1+|z|)^{-5}$ using $|1-\cos(k\cdot z)|\le |k|^2|z|^2/2$, $|\nabla\cos(k\cdot z)|\le |k|^2 |z|$, and the kernel and its gradient bounds $O((1+|z|)^{-6})$, $O((1+|z|)^{-7})$. The majorant is integrable; the second-degree Taylor coefficients are obtained cell by cell. The finitely many cells near zero are smooth. Replacing the smooth radial cutoff in the continuum term by the sharp cutoff $|z|\ge1$ again changes only a quadratic polynomial to this precision.

For that last integral write $k=t u$, $|u|=1$, and change variables $w=t z$. In $t<|w|<1$ subtract $-(u\cdot w)^2/2$ from the cosine difference. The remaining integral divided by $t^2$ has a finite limit as $t\downarrow0$ by its fourth-order zero, uniformly on the unit sphere; $|w|>1$ is integrable as well. Rotational covariance makes this finite limit of the form $a\delta_{\mu\nu}+b u_\mu u_\nu$, again a quadratic tensor after multiplying by $t^2$. The subtracted term integrates exactly to the angular coefficient times $t^2\log(1/t)$. On the three-sphere of area $2\pi^2$, the averages of $n_i n_j$ and $n_i n_j n_l n_m$ are $\delta_{ij}/4$ and the sum of the three delta pairings divided by $24$. Therefore the coefficient is
$$
 \frac{|u|^2\delta_{\mu\nu}-u_\mu u_\nu}{6\pi^2}.
$$
Finally the entire residual homogeneous quadratic is hypercubic covariant, even, and transverse by (3), because $2\sin(k/2)-k=O(|k|^3)$. Coordinate reflections and permutations allow only $c_1 |k|^2\delta_{\mu\nu}+c_2 k_\mu k_\nu+c_3\delta_{\mu\nu}k_\mu^2$ (no sum in the last term). Transversality gives $c_2=-c_1$ and $c_3=0$. This proves (4), including uniformity of the remainder by compactness of the unit direction sphere.

**Complete susceptibility.** By midpoint Poisson summation the Fourier row of $b$ in direction $\mu$ is
$$
 R^3\sum_{l\in\mathbb Z^4\ {\rm reciprocal\ translates}}
    (-1)^{l_\mu}\widehat A_\mu(R(k+2\pi l)).
$$
The nonzero images decay to arbitrary inverse order in $R$ on the centered zone by smooth compact support. Plancherel for the original Hessian, $p=R k$, and (4) give, with $P_{\mu\nu}(p)=|p|^2\delta_{\mu\nu}-p_\mu p_\nu$,
$$
 Q_\infty(R;A)=
 \int\frac{d^4p}{(2\pi)^4}\,
 \overline{\widehat A^\mu(p)}P_{\mu\nu}(p)\widehat A^\nu(p)
 \left[\frac{\log R-\log |p|}{6\pi^2}+c_{\rm W}\right]+o(1).
 \tag{5}
$$
Indeed the Fourier errors with $|p|$ beyond a fixed small multiple of $R$ vanish to any inverse order against a Schwartz profile. In the small zone $R^2$ times the remainder in (4) is bounded by $C|p|^2$ and tends pointwise to zero. The sum of squared exterior derivatives in (1) is exactly the $P$ quadratic form by Plancherel with each positive plane counted once. Taking the difference of (5) at two scales cancels the complete finite part, including the original Wilson contact contribution. The uniform $o(1)$ comparison to the signed compact integral gives (1). In the Wilson parameter $\beta=4/g^2$ the susceptibility logarithm corresponds to the gluino term $2/(3\pi^2)$ per logarithm of length. The same external-source response can be read from the [original gauge-action variations](uv_hopping_gauge_force_identity.md). A background-field effective coupling at fixed physical scale and the physical critical mass require further control.
