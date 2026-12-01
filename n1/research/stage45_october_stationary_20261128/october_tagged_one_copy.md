# Complete one-copy source expansion for the bare October conditional block

This note uses the actual October kernel at ratio three, its original branch hypotheses and tags, and the complete centered bare Wilson–Majorana pin of the [identity-coarse proof][identity]. The result is on the fixed small intrinsic-curvature rectangle of the [stationary relative-stability proof](october_stationary_covariance.md) and the same compact bare mass interval. Every coarse background \(V_0\) in that rectangle is kept fixed as a real Taylor center. All compact fine fields, all branch tags, the lifted fine Pfaffian, and the complete original and retained Grassmann coordinates are included.

For sufficiently small fixed coupling \(g>0\), the full conditional partition has a connected logarithm with volume-independent absolute coefficient bounds at retained Grassmann radius two, a positive original-source radius, and complete Pauli Taylor radius \(c g\) in the coarse perturbation \(V_{0,e}\exp(i\zeta_e\cdot\sigma/2)\). The support weight is exponential in connected cell cardinality. The perturbation radius and bounds concern the bare conditional step about fixed \(V_0\). The proof does not give a later-step input class or a joint comparison over independent far changes of the real Taylor center.

## 1. Exact factors and why stability survives the bond-tag sum

Use the forest gauge with the independent orbit Haar variables, and the real stationary \(v=v(V_0)\). The actual normalized bond factors after summing bond tags are
\[
 b_e(U;s_x,s_y)=
 \sum_t p_e(t;U,s_x,s_y)
       e^{-\beta\kappa\,\operatorname{price}(V_{0,e}Q_e(U;s_x,s_y,t)^{-1})}.
 \tag{1}
\]
The factors \(\operatorname{penaltyZ}(\beta)^{-1}\) are retained outside this formula, once per bond. Let \(\mathfrak f\) be the finite number of site-frame tags. Use as reference counting measure the independent uniform probability on these tags and multiply by the exact local site likelihood
\[
 P_x(U;s_x)=\mathfrak f\,p_x(s_x;U),\qquad
             0\le P_x\le\mathfrak f .
\]
The reference site factor is one on every configuration in the minimizing branch, independently of its tag. Choose the order of Haar and tag sums by Tonelli for scalars and coefficientwise finite sums for sources.

At the baseline \(U^0=E(V_0)\exp(iv\cdot\sigma/2)\), the bond baseline values \(b_e(U^0)\) are positive and tag-independent. The relative lower bound of the stationary proof is **tagwise in all the predictions before either tag sum**, with the same baseline and linear terms for all tags. For any fixed site tags, the product \(\prod_e b_e\) is a normalized average of the complete Boltzmann expression over all bond-tag choices. Thus, writing \(U=E(V_0)\exp(iu\cdot\sigma/2)\),
\[
 \beta[\mathcal S(U)-\mathcal S(U^0)]
   -\sum_e\log\frac{b_e(U;s_x,s_y)}{b_e(U^0)}
   -\log\frac{f(U)}{f(U^0)}
       \ \ge\ c_*\frac{\|u-v\|_2^2}{g^2} .                 \tag{2}
\]
No site likelihood appears in (2). The estimate holds for any choice of site tags, including a tag with actual zero weight. The proof of the underlying relative inequality uses the axial fallback formula even for such tags, and never divides by a tag weight.

Let \(T_N\) be the finite positive polynomial inverse square root of the actual smooth gauge Hessian at \(v\) used in the stationary proof. Its range \(R_N=O(N)\), lower bound \(T_N\ge a_1^{-1/2}\), weighted row bounds and residual quadratic estimate are all uniform in the finite volume and \(V_0\). Set \(u=v+gT_N\phi\) as an exact change of variables in the principal Haar domain. The Jacobian \(g^{d|\Lambda_c|}\det T_N\), \(d=732\), is retained. A cell variable is the complete vector \(\phi_x\), its independent uniform site tag and its 80 independent orbit Haar variables.

Extract the constant gauge/Haar/Pfaffian terms at \(u=v\) exactly. For each gauge and bond factor use its smooth constant, linear and quadratic Taylor terms at \(v\), inserting the inverse of those terms as exact local factors even on rough inputs. The Taylor remainders agree with the exact relative factors everywhere. The complete gauge linear term is a sum of singleton factors of size \(O(g|\phi_x|)\) on a bounded ball: stationarity gives \(G'(v)=g^2(\log f)'(v)\), and the latter derivative has a uniform rooted bound. The quadratic part has the complete residual \(T_N H T_N-I\) relative to product standard Gaussian. Connect each residual pair support by one fixed cell path, including the intermediate cells in its good test. Keep every Pfaffian atom minus its baseline value, and every shifted Haar ratio \(h_l\), including its hard principal-coordinate indicator. At every point of nonzero Haar weight, \(h_l\le C_H\) independently of all cells and \(g\).

Apart from the factors \(P_x\) and \(h_l\), the sum of the non-Gaussian scalar potentials \(\Phi_X\) now satisfies the exact identity that \(\frac12\sum|\phi_x|^2+\sum_X\Phi_X\) is the left side of (2). By (2) it is at least \(\alpha\sum|\phi_x|^2\) with \(\alpha>0\) independent of the finite volume and the whitening degree \(N\). In particular, it is valid before integrating the site tags and on every configuration that survives the hard Haar factors.

## 2. Source atoms and complete support accounting

The complete Gaussian Majorana integration gives \(f(U)\exp(\frac12 z^TK_Uz)\), where \(z\) consists of every exact original fine source and every retained Majorana coordinate and \(K_U\) includes all three blocks of the exact contact, shift and retained quadratic. These kernels are finite products and sums of \(M^{-1}\), the actual centered \(Q\), the on-site charge matrix and the direct local terms from the blocking kernel. No retained inverse is taken. In the forest coordinates the endpoint color rotations of all original sources are retained as finite intra-cell orbit factors. They do not change the spatial support argument.

The fixed-power compact atom construction of the previous notes applies directly to the centered \(M\) and \(Q\). To recall the needed properties, the pinned \(M\) is uniformly accretive on the real compact domain and on a common small complex link neighborhood. If \(S=I-M/\lambda\) with suitably large fixed \(\lambda\), then \(\|S^n\|\le q^n\) for \(q<1\). Each block of a fixed power depends on a finite box, and the number of nonzero endpoints is polynomial in its degree. Choose one degree large enough that \(q^n\) pays this polynomial, then a common small coefficient radius for the finitely many variables in that box. Each inverse atom is a concatenation of these fixed boxes, and each logarithm atom is a trace of such a concatenation. The joins occur at a shared matrix endpoint. Consequently the complete source quadratic and the scalar \(\log f\) have a bounded connected rooted coefficient norm with weight \(\exp[a|Y|]\), for some \(a>0\), including all canonical source coefficients at retained radius two. Gauge support is genuine before fixing the reference \(U^0\). In the remainder only a uniform bound over the real centers is needed.

Extract exactly the retained-retained reference quadratic at \(U^0\), leaving its complete difference in the source decoration. This reference scalar Grassmann polynomial is independent of fine orbit Haar. All terms with at least one original source can be globally weak Mayer factors at small radius \(r_\eta>0\), because their complete coefficient norm decreases at least linearly in \(r_\eta\). Keep the remaining retained-only source differences as short or long atoms. On all-good short supports the stationary-centered retained differences are \(O(g r)\) at fixed threshold \(r\), by compact analytic bounds. On rough supports their full real compact coefficient bound is used. The exponent is even, so the products are in the complete commutative even exterior coefficient algebra. No source or contact is dropped by this extraction.

Expand each support \(Y\) by the finite \(T_N\) neighborhood, including each cell carrying any required site tag, orbit variable or source index. A coarse edge Taylor mark is assigned to the cells of its actual endpoints. The enlarged support is connected and has cardinality at most \(J_N |Y|\), \(J_N=O((1+N)^4)\), with at most \(C J_N\) original root candidates for each new root. If an original single finite-range factor has disconnected endpoints, its declared support also includes a fixed nearest-cell connecting path. This only increases the fixed geometric constants. Bounds are obtained on the cover before identifying periodic occurrences, so all counts hold with the same upper bounds in finite quotients.

## 3. Bad-center blocks with actual site tag weights

Split scalar and retained-source atoms at original cardinality \(L_N=N+L_0\), with a fixed \(L_0\) covering the literal kernel supports. Long factors have global compact bounds. Every short support is in a coarse ball of radius \(D_N=O(N+L_0)\) about any point of that support. Choose \(r=r_N\) and call a cell good when \(|\phi_x|\le r\). If \(g B_T r\) is within the common small chart, a good support has its site tag factors \(P_x=1\) and all its Haar hard indicators equal to one.

Join bad centers whose \(D_N\) balls overlap. For each connected nonempty set \(B\) of bad centers put \(\Gamma_B\) equal to the union of its balls. Distinct components of the exact bad set have disjoint \(\Gamma_B\). Every short factor touching a bad center has its whole support in the corresponding \(\Gamma_B\). Let \(n_N=(2D_N+1)^4\) and \(\Delta_N=(4D_N+1)^4\). Then \(|\Gamma_B|\le n_N|B|\) and the center-overlap graph has degree at most \(\Delta_N\).

Use the exact bad-block measure on \(\Gamma_B\) of the [prior one-copy proof][bad], with the following additional factors: integrate its site tags against the uniform probability and keep every complete \(P_x\) whose declared support touches \(B\). Keep the actual \(b_e\) factors through their complete \(\Phi_X\) and keep all the other factors in that proof. In particular, on \(B\) require \(|\phi_x|>r\) and elsewhere in \(\Gamma_B\) require \(|\phi_x|\le r\). Use the product Gaussian normalization \(p_r^{-|\Gamma_B|}\), where \(p_r\) is its one-cell good-ball probability. Multiply by the complete exponential of the short retained-source atoms touching \(B\), whose coefficient norm is at most \(e^{K_N|B|}\) with \(K_N=O(J_N)\). All original-source terms can remain globally weak. The scalar part of this block measure is positive and can vanish. No ratio of a site weight is used in its definition.

The integrated bound needs a check because the product of removed site factors is not a strictly positive density. At any point of the block measure, set \(\phi=0\) outside \(\Gamma_B\) and choose all outside tags arbitrarily. Omitted short supports are all good, so their hard Haar constraints hold and their site tag weights equal one. Every retained Haar factor has nonzero weight almost everywhere in the block measure. The full zero extension therefore meets the condition of (2). Compare its entire scalar exponent with that retained in the block measure. The omitted short scalar potentials are evaluated on all-good supports and the long potentials are globally small. Every omitted nonzero potential intersects \(\Gamma_B\), because each was centered to be zero at \(\phi=0\). Their total cost is bounded by \((\epsilon_{\rm s}+\epsilon_{\rm l})|\Gamma_B|\). For the retained site factors use \(P_x\le\mathfrak f\), which costs at most \(C J_N |B|\log\mathfrak f\), since every affected original site is in a fixed \(R_N+O(1)\) neighborhood of a bad center. The analogous Haar costs \(C J_N|B|\log C_H\). Site weights that are identically zero only lower the integral.

This is an integrated bad-block estimate in an independent Gaussian, tag and orbit reference, rather than a conditional good estimate for a rough exterior. With \(p_r^{-1}\le2\) and \(\epsilon_{\rm s}+\epsilon_{\rm l}\le1\), integrate the Gaussian left by (2), keeping half its exponent for all bad centers. The bound in the complete coefficient norm is
\[
 \|\nu_B^{\rm decorated}\|
 \le\exp\!\left[
 -\frac{\alpha r^2}{2}|B|+
 C J_N(1+\log\mathfrak f)\,|B|+K_N|B|
 +|\Gamma_B|\{\log2+1+(d/2)|\log\alpha|\}
 \right].                                                     \tag{3}
\]
The finite site tag count, rather than a positive minimum site weight, is what pays their presence.

There is an exact expansion into compatible families of these blocks. For each short scalar, hard Haar, site-tag or retained-source factor, its good Mayer increment is its increment from one on its good support, and zero otherwise. The full factor touching any bad center is already in its unique block. For site tags the good increment is identically zero. The long factors and globally weak original-source factors are not assigned to bad blocks. Outside all \(\Gamma_B\) use the normalized good-cell Gaussian times uniform tags and orbit Haar. The complete externally removed factor \(p_r^{|\Lambda_c|}\) is retained once. This is the exact identity (2) of the [connected one-copy grouping][onecopy], with the actual tagged bad-block measures. Its derivation only partitions the integration variables according to their exact bad set and uses the disjoint collars. Independence belongs to the declared product reference and the resulting block components; it is not assumed for the original conditional law.

## 4. Ordered finite choices and connected logarithm

Here are positive, noncircular choices that apply uniformly at every retained real center in the rectangle. For the coarse perturbation added below, reserve one extra \(|\Gamma_B|\) in the bad-block exponent and use \(\alpha r_N^2/4\) for its remaining bad-center penalty. This only increases the fixed coefficient in the choice of \(r_N^2\).

Take \(b_N>0\) of order \((1+N+L_0)^{-4}\), decreasing it by a fixed factor to have \(3b_N J_N<a/2\) and \(3b_N n_N\le1\). Long scalar and retained-source potential sums with weight \(e^{3b_N |X|}\) are then bounded by \(C J_Ne^{-aL_N/2}\). Converting from small potentials to Mayer increments changes this bound by a fixed factor. Choose \(r_N^2\) of order at most \(n_N+J_N+\log(1+\Delta_N/b_N)\), with sufficiently large coefficient to make (3), when charged \(e^{3b_N|\Gamma_B|}\), have total rooted sum below \(b_N/8\). In fact the number of size-\(k\) connected bad sets with a collar meeting a given root is at most \(n_N\Delta_N^{2k-2}\), using the spanning-tree depth-first walk on the overlap graph. The exponential rate of (3) can exceed \(\log(2\Delta_N^2+16n_N/b_N)+3b_Nn_N\) by this choice of \(r_N\).

The residual quadratic good norm is at most \(C(\operatorname{poly} N)r_N^2q_0^N\), \(q_0<1\). The polynomial includes the count of possible initial cells for each dummy path root. The factor from the path support weight is bounded, since its length is \(O(N)\). The degree \(N\) can therefore be fixed large enough that the residual and both long families have total rooted Mayer sum at most \(b_N/32\). Exponential tails beat the displayed polynomials while choosing this degree. Freeze \(N,r=r_N,b=b_N\) at their resulting values. Choose the upper bound on \(g\) positive and small enough for the stationary compact neighborhood conditions and for the remaining good scalar, Haar and retained differences, with their complete rooted counts, to cost at most \(b/32\). Their good potentials are \(O(g r^3+g r)\) for fixed \(N,r\); the exact stationary force estimate above is essential for the \(O(gr)\) bound. Choose a fixed positive \(r_\eta\) so that the globally weak original-source factors cost at most \(b/32\). The omitted scalar potentials in (3) thereby have total norm below one.

The [connected grouping theorem][onecopy] then applies in the complete absolute coefficient algebra, because the decorated bad-block rooted norm is below \(b/8\) and all weak norms together can be made below \(b/8\). The constants in that theorem are not altered by the type of the positive site reference. It gives a connected logarithm with rooted \(e^{b|X|}\) norm at most \(b/4\) for the small remainder, after its exact retained reference Gaussian and scalar factors have been extracted. For the real conditional expectation divide by the actual source-free scalar partition, or equivalently subtract the zero-source logarithm. Subtracting those coefficients is a contraction of the coefficient norm. The reference Gaussian remains a finite rooted term and is not asserted small. Every higher retained degree is obtained in the same convergent logarithm.

## 5. Joint coarse Taylor coefficients at radius proportional to \(g\)

Freeze the exact real fine coordinates at \(V_0\), including \(E(V_0),v(V_0),T_N(V_0)\) and the Haar domain. Change only the retained argument to \(V_e=V_{0,e}\exp(i\zeta_e\cdot\sigma/2)\). At any fixed real fine \(U\) all branch tests, masks and tag probabilities are consequently unchanged. In particular no analytic continuation in a fine rough branch is needed.

For a prediction \(Q\) define the analytic price increment
\[
 D_e(\zeta;Q)=
   \operatorname{price}(V_{0,e}e^{i\zeta_e\cdot\sigma/2}Q^{-1})
      -\operatorname{price}(V_{0,e}Q^{-1}).
\]
The price is continued by \(1-\tfrac12\operatorname{tr}\) in this matrix chart. Let \(Q_e^0=Q_e^{\rm g}(U^0)\), the common real stationary predictor for every tag. Extract the exact external factor \(\exp[-\beta\kappa D_e(\zeta;Q_e^0)]\) on each coarse bond. For fixed fine \(U\) and site tags, the remaining factor that replaces \(b_e(U;0)\) by \(b_e(U;\zeta)\) is exactly
\[
 R_e(\zeta)=
 \sum_t\omega_{e,t}\,
 \exp[-\beta\kappa\{D_e(\zeta;Q_e(t))-D_e(\zeta;Q_e^0)\}],
 \qquad
 \omega_{e,t}=
 \frac{p_e(t)e^{-\beta\kappa\operatorname{price}(V_{0,e}Q_e(t)^{-1})}}
           {b_e(U;0)} .
 \tag{4}
\]
The weights are defined even when site tags have zero likelihood, and are nonnegative and sum to one. Their denominator is a positive bond sum for the chosen site tags. No bound on its inverse is used. The exact extracted factor only depends on \(\zeta_e\) at fixed base. Its logarithm is an external local scalar contribution and cancels from the source-normalized conditional functional at every \(\zeta\).

At a common Taylor radius \(s\le1\) in the three coarse coordinates, let \(\|\cdot\|_s\) sum absolute coefficients. The price increment difference equals a trace of \(V_{0,e}(e^{i\zeta_e\cdot\sigma/2}-I)[Q^{-1}-(Q_e^0)^{-1}]\) times \(-1/2\). The absolute matrix exponential series then gives
\[
 \|D_e(\cdot;Q_e(t))-D_e(\cdot;Q_e^0)\|_s
      \le C s\|Q_e(t)-Q_e^0\|
      \le C s\|u-v\|_{\mathrm{local}} .                        \tag{5}
\]
The second inequality holds for every tag by the small-support and compact complementary-support estimates of the stationary proof. It does not differentiate the branch weights. Enlarge the declared \(e\)-support to include the short neighborhood from \(T_N\), as well as its site tags and marked edge. At \(s=c_\zeta g\), (5), \(u-v=gT_N\phi\), and \(\beta=4/g^2\) give for this support \(X_e\)
\[
 \|R_e-1\|_s\le e^{C c_\zeta\sum_{x\in X_e}|\phi_x|}-1,
 \qquad
 \|R_e\|_s\le e^{C c_\zeta\sum_{x\in X_e}|\phi_x|}.             \tag{6}
\]
On all-good supports the first inequality gives a weak Mayer factor with total weighted rooted sum at most \(b/32\), after choosing \(c_\zeta\) sufficiently small at fixed \(N,r_N\). Include these supports in the original choice of \(D_N\). On a support meeting a bad center, include the whole \(R_e\) in its unique block. Such supports lie entirely in \(\Gamma_B\), with multiplicity per cell bounded by a finite \(I_N\) independent of \(B\) and the volume. Their product has norm at most
\[
 \exp\!\left(C c_\zeta I_N\sum_{x\in\Gamma_B}|\phi_x|\right)
 \le
 \exp\!\left(\frac{\alpha}{4}\sum_{x\in\Gamma_B}|\phi_x|^2+
                  \frac{(C c_\zeta I_N)^2}{\alpha}|\Gamma_B|\right).
\]
Take \(c_\zeta\) also small enough that the second coefficient is at most one. The full bad-block integral still has Gaussian exponent at least \(\alpha/2\) for integration and \(\alpha/4\) at its bad centers. Its Taylor-plus-Grassmann total variation obeys (3) with \(\alpha/4\) in the first term and an extra \(+|\Gamma_B|\) in the exponent. This is the reserved choice of \(r_N\) in Section 4. The marked bad/weak grouping is exact, with the same complete scalar measures and only the displayed norm estimate on the new decoration. It retains the original coarse-noise normalization and its true rough branches.

Thus the exact logarithm after the specified external factors has a uniform rooted bound in the joint complete coefficient norm at \((2,r_\eta,c_\zeta g)\). It gives the fully source-normalized logarithm by removing exactly the coefficients of Grassmann degree zero, with the same connected norm. A fixed Taylor chart at positive \(g\) is sufficient for this statement. The radius proved here shrinks linearly as \(g\) tends to zero.

The full repeated interacting \(\rho_k f_k\), propagation to the chosen next-scale norm and physical source normalization at the critical trajectory remain open. See the [scope and exact replay](README.md#scope-review-and-replay).

[identity]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/17bdd6e2b113a596c493668c7cc1841801e9cc65/n1/research/stage45_thermal_gap_followup_20261128/october_identity_covariance.md
[bad]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage40_followup_20261124/quartic/one_copy_bad_block_bound.md
[onecopy]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/1393f147044ca7e3357b55e805cbdd4beca172c6/n1/research/stage40_followup_20261124/extraction/one_copy_connected_logarithm.md
