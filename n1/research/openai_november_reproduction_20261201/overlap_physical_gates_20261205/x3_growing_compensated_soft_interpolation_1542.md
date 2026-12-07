# X3: audit and growing-order compensated soft interpolation

This preserves the original source, Wilson/collar history and physical massless normalization. \(G_k\) is a comparison function formed from actual positive physical masses, not a modified ensemble for the X3 observable. The purpose is to remove the ultraviolet portion of the needed relative comparison deterministically and identify the exact remaining soft count. No ambient count or score is claimed.

## Audit of the deepest bound, including true exact-singular fields

On a regular field one chiral quaternion pair consists of two complex slots on each opposite chirality. Its oriented Pf mass factor relative to the physical \(p=p_0\) is \(1+m^2\rho^2\), \(\rho^2=(1-\sigma^2)/\sigma^2\), for the literal \(D_m=mI+(1-m)D\). A true exact quartet contributes \(m^2\) times its positive reduced coefficient. For \(G_k\) defined by the alternating physical mass product, each regular factor is \(h_k(x)\), \(x=m^2\rho^2\), and an exact quartet contributes \(c_k m^2\) times the reduced coefficient, \(c_k=\lim_{x\to\infty}h_k(x)/x>0\). This exact-zero formula is obtained using the product of positive masses directly, not dividing by p at a zero. The bound \(1\le h_k(x)\le1+x\) holds by its log integral, and \(0<c_k\le1\). At neutral exact (2,2), \(p_{\rm red}\) is the degree-one physical mass-square coefficient; a hard crossed leg on the exact complement uses \(D_{\rm red}^{-1}-I\), because that complement commutes with chirality and the original opposite-chiral identity contact vanishes. Pure charged or larger kernels give no original raw epsilon term by the exact saturation classification. The translation weighting of a rank-four positive local trace does not move the source: it translates only its upper bound, with AP rephasing unitary. The prior inequality bounds the sum of absolute regular-deletion contributions and the absolute exact raw contribution. Accordingly it bounds their total signed error, not their sign, and does not assume exact strata Haar-null.

## Uniform control for growing comparison order

Put \(L=\log k\) for \(k\ge3\). In the exact formula
\[
 \log h_k(x)=\int_0^\infty e^{-v/x}(1-e^{-v})^k\,{dv\over v},
\]
the function \((1-e^{-v})^k\) differs from \(\mathbf1_{v\ge L}\) in weighted \(L^1(dv/v)\) by \(O(L^{-1})\). On \(v\ge L\) use \(|1-(1-e^{-v})^k|\le e^{-(v-L)}\); on \(L/2\le v<L\) use \((1-e^{-v})^k\le e^{-e^{L-v}}\) and \(1/v\le2/L\). On \([1,L/2]\) the error is \(e^{-\sqrt{k}}\) times a logarithm; on \(0<v<1\) use \(v^k\). Therefore uniformly for all \(x>0\),
\[
 \log h_k(x)=E_1(L/x)+O(L^{-1}),\qquad
 E_1(u)=\int_u^\infty e^{-v}\,{dv\over v}.
\]
Consequently \(h_k(x)\asymp\max(1,x/L)\), and \(c_k=e^{-\gamma}L^{-1}\exp(O(L^{-1}))\) from the usual logarithmic asymptotic at zero. In particular all constants in the reciprocal spectral bounds can be kept explicit as
\[
 \rho^2/h_k(m^2\rho^2)\le C L/m^2,\qquad
 \rho/h_k(m^2\rho^2)\le C\sqrt L/m.
\]

The absolute error \(O(L^{-1})\) should not be summed over V high modes. Instead use a much stronger high-band estimate: uniformly for \(0\le x\le1/16\),
\[
 \log h_k(x)\le C k^{-16}.
\]
In the original integral in u, the contribution \(u\le1\) is at most \(x^k/k\). For \(u\ge1\) discard \(1/u\) and maximize at \(x=1/16\) by monotonicity. The integral over all \(u>0\) with that discarded factor is \(16\,B(16,k+1)\le Ck^{-16}\), by \(v=e^{-u/16}\). Thus for \(k=N,\ m=1/N\), the product over **every true** \(\sigma\ge4/N\) is \(1+O(N^{-12})\), even for the worst compatible gauge history: at most \(3V\) quaternion units each see \(x=m^2(1-\sigma^2)/\sigma^2\le1/16\). This is uniform ultraviolet insensitivity, requiring no global eigenvalue count or probabilistic spectral approximation. All \(\sqrt{j}m\) remain legitimate actual positive physical masses. For an exact quartet the full weight still contains its explicit factor \(c_k m^2\), not a fictitious zero-mode subtraction.

## Exact interpolation and a local scalar damping inequality

Differentiating the finite binomial product gives the simple exact form
\[
 I_k'(x)= {k!\,x^{k-1}\over \prod_{j=1}^k(1+jx)},\qquad
 x I_k'(x)=\prod_{j=1}^k{jx\over1+jx},\quad I_k=\log h_k.
\]
For fixed cutoff and k, differentiate the original positive comparison partition for mass m>0 and then integrate down to m=0:
\[
 \log {Z_{G_k(m)}\over Z_0}
 =2\int_0^m
   {\mathbb E_{G_k(u)}\!\left[
     \sum_{\text{positive quaternion pairs}}
       \prod_{j=1}^k {j u^2\rho^2\over1+j u^2\rho^2}
        + q_0/4\right]}
      \,{du\over u}.
\]
The expectation is with the genuinely positive \(G_k(u)\) comparison weight and original gauge factors at the same physical coupling. Each exact q0 slot contributes through its explicit zero-mass scaling factor; \(q_0/4\) is valid with the actual index/quaternion multiplicities (and the determinant formula itself gives this exponent without assuming neutral genericity). At fixed finite N the interpolation starts at \(Z_0\) by positivity continuity and \(0\le G_k(u)\le p_u\); no uniform-in-N interchange at zero is made. This identity does not identify the positive comparison distribution with the original sea. The nonnegative soft count expectation integrated in \(du/u\) is the actual missing input. Its \(\sigma\gtrsim4/N\) part is harmless at \(k=N\) by the previous exact factor estimate (equivalently integrate each high term before summing; a uniform instantaneous derivative for this range follows also from \(xI_k'\le k!\,x^k/\prod(1+jx)\)).

There is also an exact convexity allowing ambient-safe *scalar* mass damping. Put \(a_j=(1+jx)^{-1}\); at \(x>0\)
\[
 {x(I_k''+(I_k')^2)\over I_k'}=
 \prod_j(1-a_j)+\sum_j a_j-1\ \ge0
\]
by the elementary union bound. Thus \(h_k\) is increasing and convex. The product on each field is positive increasing convex as a function of \(m^2\), also on singular strata after factoring the correct power of \(m^2\). Consequently pointwise
\[
 G_k(\sqrt{t}\,m)-p\le t\,\bigl(G_k(m)-p\bigr),\quad 0\le t\le1.
\]
For example \(t=r_x/4\) on a translation-invariant isolated rank-four sector gives a \(1/V\) gain on the integrated excess by exact translation. This is a useful comparison for adaptive scalar probes, but is not a substituted local chiral spurion or proof of its source coefficients. A naive swap to a smaller adaptive mass loses inverse powers in the actual source estimate; convexity alone cannot close the gate.

## Deep reduction in terms of compensated excess

The 15:12 spectral and rank argument accepts growing k. Let \(0<\delta\le s\le1/2\) and \(\delta\le c m/\sqrt L\) for a small fixed c. On every affected regular configuration \(\sigma_1<\delta\), set \(x_1=m^2\rho_1^2\gtrsim Cm^2/\delta^2\), hence \(x_1\ge C'L\). Then \(h_k(x_1)-1\gtrsim x_1/L\) and
\[
 G_k-p\ge p\,[h_k(x_1)-1]\prod_{j>1}h_k(x_j).
\]
Thus the \(s m^{-4}\) nonexceptional pole term can use the **excess** \(G_k-p\) with cost \(L^2\), and the translated isolated twice-occupied term can use the same excess with cost \(L^{3/2}\) times \(V^{-1}m^{-3}\). On the actual exact mixed sector \(p=0\), its explicit compensated m² factor and positive-spectrum hard bound give the identical latter estimate; all phase/absolute distinctions from the audit apply. Consequently the deepest regular deletion plus actual exact mixed raw remainder is bounded in absolute physical normalization by
\[
 C\left(s L^2 m^{-4}+V^{-1}L^{3/2}m^{-3}\right)
       \left({Z_{G_k(m)}\over Z_0}-1\right).
\]
At \(k=N,\ m=N^{-1}\) and \(s=N^{-5}/\sqrt{\log N}\), the right side is
\(C N^{-1}(\log N)^{3/2}(Z_{G_N(1/N)}/Z_0-1)\). In this tilted ratio all **positive hard** spectrum away from \(4/N\) already costs only \(1+o(1)\) deterministically, so a good low-sector integrated estimate could yield a genuinely polynomial pressure comparison without having to cancel a free ultraviolet volume estimate inside a crude proof. Present full-ensemble pressure still does not supply this, and the intermediate logarithmic-to-polynomial spectral bands remain open.

For the interpolation formula's moving comparison distribution, the high-band derivative is uniformly integrable directly, without interchanging a configuration-dependent expectation and the mass integral. On \(\sigma\ge4/N\), put \(x_m=m^2\rho^2\le1/16\), \(m=1/N\). For any \(u\le m\) the first factor of \(xI_k'\) at \(x=(u/m)^2x_m\) is at most \((1+x_m)(u/m)^2\) times its value at \(x_m\), and all other factors are monotone. At \(x_m\le1/16\) the full product is at most \(\prod_{j=1}^k j/(j+16)=16!k!/(k+16)!\). Multiplying by \(3V\) and integrating \((u/m)^2\,du/u\) shows that the high part of the interpolation contributes \(O(Vk^{-16})=O(N^{-12})\) irrespective of how the positive comparison distribution varies with u.

The convex damping extension at an exact stratum uses exponent q0/4≥1 of m², in particular the mixed quartet q0=4 relevant here. The original untwisted source classification excludes smaller nonzero nullity for this application. Even without that classification, the scalar convexity claim is needed here only on the regular and exact mixed (2,2) sectors; no convexity would be inferred on a hypothetical q0=2 stratum from its square-root mass power.
