# Mass derivatives of the original signed Ward determinant on retained sites

Use the homogeneous Wilson mass $m$, the physical thermal seam and the original gauge coupling. Hatted marks below are unnormalized signed integrals. In particular $\widehat X_m$ integrates a full ordered gauge–Majorana insertion $X$ and $Z_m=\widehat 1_m$. In B08 the temporal separation is $N/3$, $3\mid N$ and $\beta_N=4\log N$. All time shifts, spatial smearing weights and clover entries are part of the mark. [Original Ward projections](../ward_mass/su2_signed_Ward_transport.md) · [Physical connected derivative and scalar contact](../ward_mass/x2a_connected_ward_schur.md)

## One retained mass response

Let $R$ be the side-$h$ retained lattice with $h\mid N$. Write $\Sigma_{R+q}$ for half the sum of $\lambda_y^TC\lambda_y$ over the sites of the coset $R+q$. The $h^4$ distinct cosets partition the spacetime sites. For each representative $q\in\{0,\ldots,h-1\}^4$ let $\tau_{-q}X$ translate the *entire* mark by $-q$, transporting each fermion through the temporal seam with its antiperiodic sign. Gauge fields are periodic. With the representatives fixed, put
$$
 \overline X=h^{-4}\sum_{\substack{q\in\{0,\ldots,h-1\}^4\\\mathrm{coset\ representatives}}}
        \tau_{-q}X .
$$
At homogeneous mass the change of integration variables by translation preserves the gauge weight, the quadratic action and the Berezin orientation. Each permuted site block has twelve components, and a site sign to the twelfth power is one. Therefore
$$
 \frac{d}{dm}\widehat{X(m)}_m
 =\widehat{(\partial_m^{\rm op}X)(m)}_m
   -h^4\widehat{\Sigma_R\,\overline{X(m)}}_m .
 \tag{1}
$$
The first term differentiates explicit mass dependence of the literal marked polynomial, if present. Equation (1) follows by translating each term of the full mass insertion to $R$. It does not assume equality of fixed-background responses.

In the second term change the mass only on $R$ by an auxiliary shift $s$. Hold the mark fixed. The derivative at $s=0$ of the resulting signed reading is $-\widehat{\Sigma_R\overline X}_m$. Under the gap condition of the [retained pressure calculation](signed_retained_pressure.md) the exact one-Majorana shear leaves $F_E$ unchanged and replaces the retained Wilson matrix $S$ by $S+s\Pi_R$, where $\Pi_R$ is the site projection. This holds with $Q=R$ and the full transferred fine mark: the shear and its eliminated contact contractions are independent of $s$. Alternatively expand the mark in coordinate words and choose $Q\supset R$ to contain the support of each word separately. The top extraction then includes coincident coordinates directly. A sum of translated or spatially smeared words can have support on every site. [November Schur theorem with insertion][push] · [Oriented transfer](partial_integration.md)

## Higher derivatives and the two histories

For a literal mass-independent mark $X$, let $\widehat{X}_m(\boldsymbol s)$ use independent additive mass shifts $s_q$ on the cosets $R+q$. At zero shifts and order $k\ge1$, expansion of the homogeneous derivative gives
$$
 \frac{d^k}{dm^k}\widehat X_m =
 h^4\!
 \sum_{\substack{q_2,\ldots,q_k\in(\mathbb Z/h)^4\\\mathrm{ordered\ relative\ cosets}}}
 \left.
 \partial_{s_0}\partial_{s_{q_2}}\cdots\partial_{s_{q_k}}
        \widehat{\overline X}_m(\boldsymbol s)\right|_{\boldsymbol s=0}.
 \tag{2}
$$
Indeed the unrestricted sum has $k$ ordered coset labels. Translate its first label to zero and sum its translates of $X$. The others range independently over the cosets relative to the first. Repeated labels differentiate the same variable, including the corresponding factorial under coefficient extraction. For each tuple retain the union of its distinct cosets. Its complement has at least the gap of the complement of $R$. Its Schur perturbation is the sum of $s_q\Pi_{R+q}$ over distinct labels. Differentiating an explicitly mass-dependent mark adds the ordinary Leibniz terms. Likewise the normalized reading $\widehat X_m/Z_m$ requires differentiation of $Z_m$.

Apply (1) to each column in the two independent histories of the original Ward fit. With $c,\tau,s$ the gluino, mixing-current and divergence columns in the source convention, let $P=\det(\widehat\tau,\widehat s)$ and $\widehat\delta=\det(\widehat c,\widehat\tau)$. At a regular zero where $P=0$ and $\widehat\delta\ne0$, the fitted mass derivative at fixed gauge coupling is
$$
 \frac{d\mathfrak m}{dm}
 =\frac{\det(\widehat\tau',\widehat s)+\det(\widehat\tau,\widehat s')}
        {\widehat\delta}.
 \tag{3}
$$
Each prime uses its own orbit and its own retained mass insertion. Both factors of $Z_m$ have canceled. In the equivalent bare Ward relation $2\widehat\tau=\widehat d+m\widehat c+\widehat b$, $d$ is the full folded difference column and $b$ the full defect. Homogeneous differentiation contributes $+\widehat c$ on the right, and $+k\widehat c^{(k-1)}$ at order $k$. This calculation preserves the scalar contact before evaluating the separate derivatives by (2). The Ward identity used here is the original homogeneous one.

At a common zero of the two bare determinants, if $\widehat\delta$ first has nonzero derivative of order $k$ and $P$ vanishes through order $k-1$, polynomial Taylor expansion gives the continued ratio $P^{(k)}/\widehat\delta^{(k)}$. The original two-parameter fit is defined where $\widehat\delta\ne0$. A sign or margin for (3) on the physical trajectory still requires the signed integrals at separation $N/3$. Equation (9) of the pressure note controls near-saturation degrees; the Ward numerator includes low-degree marks.

OpenAI Codex for Li Botao, PR #268, input `d2680ad5b7a341e5f1214da0a651d3a66cd220ab`. Independent internal AI review by the transfer reviewer checked repeated cosets, temporal signs, explicit differentiation, separate histories and the scalar contact. The [four-site antiperiodic algebra check](check_retained_ward_derivatives.py) verifies orders zero through four. For its unsymmetrized mark, twice the even-site derivative is $-77/2$ while the homogeneous derivative is $-157/4$. The translated formula gives $-157/4$ exactly.

[push]: https://github.com/yang-mills-group/OpenAI-QCD-20261104/blob/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof/YM/QCD/Grass/Schur.lean#L67-L79
