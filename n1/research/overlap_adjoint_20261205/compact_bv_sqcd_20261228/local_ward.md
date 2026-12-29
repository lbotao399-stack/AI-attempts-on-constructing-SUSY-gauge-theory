# Ward insertions and the sixteen local color columns

## 1. What changes for a local column

This calculation is for the **interacting** fitted SU(2) trajectory in issue [305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305), E07.2, E08.2, E10.2 and E12.2. Li Botao, operator. OpenAI Codex GPT-6, 28 December 2026 UTC. Input `cdfde4bc5c0ececf3963013c70e77f269a17602c`. The result is conditional on the hypotheses of the inputs below, including the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02), blob `693327be07b624cd7c98344da10f6c6bab533fbb`, sections 7–16, 118–120, in particular Proposition 118.6 and Lemma 118.7.

[PR 1235](../overlap_cubic_contacts_dec28.md) treats path columns, including unblocked cells. An unblocked cell still has an **open color at its root**. A local column $h_{i,v}$ is an equivariant function of the links, so $h_{i,v}^T X_v$ is already invariant. An independent rotation of a site does not annihilate it. In fact a current against one local equation has an $a^{-2}$ term of computable nonzero coefficient in the **original unmodified** observable. See [the example and its limit](local_covariance.md).

Here we give a different finite operation from the incidence exclusion in [Raw (3)](../overlap_breaking_multiple_contacts_dec28.md). All local directions can use **all** sites, including the center of a physical insertion. At most a scalar and six components of **one onsite bilinear** are needed in the operator and scalar exponents. The bilinear is used only for a dimension-$9/2$ row meeting one local equation. In particular it is absent for currents and for all ordinary local measurements. This is a sufficient list. No necessity of six independent coefficients is claimed. See [the canonical source extension](local_bv.md) for the BV identity and the induced derivative contacts.

### Inputs on the same law

Use the original massless adjoint Majorana half-overlap with the fixed orientation, smooth supported gauge collar, periodic links, antiperiodic fermions on all four axes, trivial imposed center, zero angle and positive exponent. Keep the original common vacuum $\mathcal Z$, including all saturations. Use the same increasing schedule with the almost-every-coupling and zero-energy selections. Fix a selected sufficiently large physical period $d$ and a sufficiently large retained level $t$ before taking the cutoff limit. Later take the selected period limit on the original local readings. Use $a=a_N$, $M=a_0/a$, $m_s=a_0/a_s$, $H_s=M/m_s$, $y=x_N=x+11\log(M)/(3\pi^2)$.

All links in this and the two following calculations refer to the input revision above. We use the following results in their stated regimes.

| Name | Input |
|---|---|
| Raw | [separated signed coefficient (1)–(2)](../overlap_breaking_multiple_contacts_dec28.md) |
| Physical | [physical products (1) and sections 2–5](../overlap_breaking_multiple_products_dec28.md) |
| Release | [singletons at ancestors (2)](../overlap_reconstruction_release_dec27.md) |
| Current | [clover current definitions (1)](../overlap_original_current_matrix_dec27.md) and [modulus (1)–(3)](../overlap_absolute_modulus_dec27.md) |
| Local | [held stencils and restricted orders, section 2](../overlap_joint_schedule_local_dec26.md) |
| Table | [mixed contractions (1)](../overlap_joint_schedule_table_dec26.md) and [joint local matrix (2)](../overlap_spectrum_moments_dec25.md) |
| Graph | [enlarged grid (6) and section 4](../overlap_reconstruction_averages_dec27.md) and [multiple rows, section 4](../overlap_breaking_multiple_averages_dec28.md) |
| Products | [connected recursion (2)–(7)](../overlap_schedule_products_dec26.md) |
| Columns | [readings and inverses (1)–(8)](../overlap_schedule_columns_dec26.md) |

## 2. Source convention

Use a fixed finite **separated** list of the physical occurrences of Raw. Let $U$ denote one of the two normalized equations, one of the six normalized breaking parts or a component of the specified clover currents including their two spin projections. For a current move a physical central difference onto its smooth test. Keep bounded smooth tests and fixed positive distances between the closed physical supports. Distinguish every occurrence by an odd marker $\alpha_i$. Call the dimension-$9/2$ rows $U_9$ and the currents $U_7$. Use the original test units including $Z_N$ wherever prescribed.

Allow finitely many local ordinary ($O$) and corrected equation ($E$) directions of Table, with arbitrary bounded deterministic weights in their site units $a^{5/2}$ and $a^{3/2}$. Include spin and charge choices and all rank conventions. More generally take equivariant Borel columns on fixed stencils with bounds $C(1+y)^C$. For the comparison using the actual finite means assume the mixed **means** on these extra directions stay bounded, or keep the polynomial cost in error bounds as described below. We also allow scalar gauge singlet averages $Y$ on fixed fine stencils with analogous envelopes and site weight $a^4$, marked by even square-zero variables. Use the full graph $W$ of Raw, the complete retained history $A$ through $t$ and all exterior coefficients there. Test by arbitrary jointly Borel functionals of norm at most one. The result below concerns the local elementary directions. Joint *path* and local elementary directions require a further estimate.

Work in source order throughout. For one coefficient stack the ordinary rows in $r$ and the equation rows in $F$ as in Raw, and put $z=B_t^T\zeta$. Let $\xi,\eta$ carry the local equations and ordinary directions. The characteristic polynomial with polarizations $\vartheta$ on the centered physical letters is
$$
 \exp\left(\xi^T F C^{-1}r+\tfrac12 r^TC^{-1}r\right)
 \exp\left(\vartheta^T C^{-1}(F^T\xi+r)+
              \xi^T F C^{-1}z+r^T C^{-1}z\right)
                  \Phi(\Psi;\vartheta+r+z).                       \tag{1}
$$
Local columns have no births. The equation correction on the **whole list** is already in (1). Use the actual physical stencils and derivatives in the specified order, and the scalar gauge factors. The wedge operations on $\zeta$ stay outside the centered product. This defines $Z$ as a source series of measured vector measures, with the sign of every shuffle. Convert to field order only once on the full coefficient with $b$ odd labels by $(-1)^{b(b-1)/2}$ as in Products. Denote the same series with the elementary and gauge-average markers set to zero by $Z_{\rm ph}$. Write $\nu(I)$ for its physical coefficients with $W$ forgotten.

## 3. Two finite changes

**Operator.** For every pair $(U_9,E)$ form the deterministic coefficients of [the weight-three construction](local_transfer.md#3-the-six-dimensional-correction). Add a vertex with the two markers, in their original order, of the form
$$
       \sum_{v}\sum_{\lambda<\rho}
          c_{\lambda\rho}(v)\sum_{b=1}^3 X^b_\lambda(v)X^b_\rho(v).           \tag{2}
$$
Here $\lambda,\rho$ are the four spin indices and $b$ is adjoint color. The coefficients are in source units. Fixed basis and weight conversions are included in $c$. Each is $O_\epsilon(a^{1-\epsilon})$. Use the centered letters at the microscopic start. More precisely take the sum over disjoint such pairs, including the empty choice. Delete those labels from (1), insert their ordered centered vertices in the remaining centered polynomial, and restore the original permutation. There is no further direct shift of these added vertices by (1). They are introduced **after** the shifts. Call the result $Z_{\rm op}$.

**Number.** Let $L$ be the logarithm of the scalar coefficient polynomial obtained from $Z_{\rm op}$ by forgetting $W,A$ and taking exterior degree zero. Its constant term before taking the logarithm is one. The logarithm uses the finite nilpotent series, in the same graded algebra. From $L$ keep only these monomials with the indicated distinct labels, signs and powers:
$$
            U_7 E,\quad U_7 O,\quad U_9 E,\quad U_9 O,\quad
                     U_9 E E E .                                 \tag{3}
$$
Call their sum $K$. Set $Z_{\rm sub}=\exp(-K) Z_{\rm op}$. No fieldwise scalar coefficient is inverted. In section 5 we give a local version of the numbers and an option to omit the last type for the Table data. The log prescription fixes also the finite part in one convention.

Both operations have exact inverses on the finite list including the set-aside centered vertices. For (2) change the signs on the added vertices, keeping the coefficients computed on the original data. For any fixed nonempty collection of disjoint pairs the coefficient of the double operation is the sum of $(-1)^{|J|}$ over its subcollections $J$. Overlapping pairs have zero product of their markers. The vertices have even parity in both letters and markers, so there is no change of the shuffle sign in this sum. For (3) multiply by $\exp(K)$. Apply the inverses in reverse order. A value of the completed limit alone does not recover the inverse insertions.

## 4. Comparison

Set
$$
   M_{EO}=\mathbb E_0[(F C^{-1}r)_{EO}],\qquad
   P_{\rm loc}=\exp\left(\sum_{E,O}\xi_E M_{EO}\eta_O+
                     \sum_Y z_Y\mathbb E_0 Y\right),               \tag{4}
$$
where the notation on the first right hand side strips the markers, and $\mathbb E_0$ is the actual original vacuum mean. For every fixed coefficient, on the stated output,
$$
 \boxed{\displaystyle
 \left\| Z_{\rm sub}-
       W_*dH\otimes\left(P_{\rm loc}\,\nu\right)\right\|_{\rm TV}
                    \le C_{\epsilon,t,d}\,a^{1-\epsilon}.}          \tag{5}
$$
Here $dH$ is product probability Haar on the fine fundamental links and $\nu$ is the **full physical polynomial** in its markers, with the exterior output. Multiplication includes all permutations into source order. The deleted labels and the contact terms in (3) are never inserted into $\nu$. Fixed polynomial envelopes for (4) are absorbed with a smaller initial $\epsilon$. The power estimate uses finite-cutoff means on the right. Only the mean replacements themselves need extra bounds to pass to fixed numerical limits.

For the sixteen Table directions the replacement of $M_{EO}$ by the discrete sum with the numerical matrix $G$ costs $C\beta_{\rm bare}^{-1/60}$ on bounded profiles, by Table and Physical. This second conclusion uses bounded gauge means. On the sampled smooth data with limiting gauge means this gives the corresponding measured factor times Physical (1) at separated points. The estimate remains valid at each **fixed** separation stage with its own constants. One can use it on the separated terms in [the ordered prescription (4)–(5)](../overlap_breaking_multiple_limits_dec28.md), with the same physical pair multipliers and derivatives of the resulting joint test. The local operation here is used on those terms in place of deleting an elementary column near a physical support. No conclusion for arbitrary bare physical diagonals or for a simultaneous increase of the period and cutoff is needed.

## 5. Proof from the marked estimates

First forget $W$. [The transfer proof](local_transfer.md) works before the supports of the different physical profiles can meet and through their meetings at the later levels. Its conclusion at $t$ is as follows.

* In the regular increments and exceptional packing, every connected term with at least one local tag (including $Y$) has total cost $O_\epsilon(a^{1-\epsilon})$ at fixed $t,d$ after (2). Pure physical entries cost $O_\epsilon(a^{-\epsilon})$.
* In the accumulated **numerical exponent**, every mixed term beyond (3), every pure $OO$ term and every term with further local labels beyond $EO$, $EE$ or a single $Y$ costs $O_\epsilon(a^{1-\epsilon})$. A scalar with odd parity in the odd labels is zero. No small bound is needed on the pure physical numerical exponent here.

To see the use of these statements write the integrated polynomial on $A$ as $\exp(S)R$ with $S$ the accumulated deterministic numbers through $t$, $R$ the restoration with these numbers omitted. Give the latter the same unmarked normalization, so $S(0)=0$ and the empty reading $r$ of $R$ has body one. At fixed $t,d$ the absolute bounds on the unmarked restoration and its normalization in [Retained section 4](../overlap_joint_schedule_variation_dec26.md) are finite. Thus $R$ and $\log r$ satisfy the first bullet, since a local tag has to occur on some restored entry. This is a bound **after** the integrations to $t$. We have the exact scalar identity $L=S+\log r$. For the pure physical part $\exp(S_{\rm ph})$ is bounded to arbitrary small power loss by the bounded empty reading of Physical multiplied by the finite inverse of $r_{\rm ph}$. On the pure elementary list, (1) at empty output gives $L_{EE}=0$ exactly, $L_{EO}=M_{EO}$ exactly and $L_Y=\mathbb E_0Y$ exactly. In particular a bare $EE$ number produced by a grouping cannot be counted as a new covariance. It follows that $S-K-S_{\rm ph}-\log P_{\rm loc}$ has only coefficients $O_\epsilon(a^{1-\epsilon})$ apart from the identically zero pure physical part. Expand at the fixed order and choose the individual losses smaller first. This proves (5) without $W$.

For (1) and (2) all fine vertices including the output multiplications pulled back as in the transfer proof are gauge singlets. For the graph use Graph section 3, with the fixed-stencil averages left at their actual sites. In the **arbitrary-power error only**, expand every source at its microscopic positions. Use the chain truncation and held face estimates of [multiple release section 2](../overlap_breaking_multiple_release_dec28.md). The adjoints on the left are precisely the output multiplications. At fixed coordinates their columns have [Retained (7)](../overlap_joint_schedule_variation_dec26.md), and at fixed first draw their dependence is on the first window there. The added bilinear has one site, with deterministic coefficients. The number of additional windows is bounded at fixed order and the total cost, including $\exp(-K)$, is at most polynomial in $M$ by the transfer proof. On each long interval one can choose the selected bonds avoiding all these windows. Restore the whole original signed marginal before the site rotations of Graph. Through rotations cancel with the local slots, and embedded sites of $t$ are grid vertices. The result is $W_*dH$ times the original integrated coefficient on $A$, up to $C_P a^P$ for any fixed $P$. This gives (5), including the unprojected output. The same proof allows the additional **upper grid readings** of Graph (6) subject to its exact grid and size hypotheses.

**Local version.** Section 5 of [the transfer proof](local_transfer.md#5-support-and-scalar-tail) allows (3) to be replaced by just the corresponding accumulated scalar terms down to $m_s\asymp M^\kappa$ up to a last ratio, $0<\kappa<1/4$. This gives the power $1-4\kappa-\epsilon$ in (5) and permits physically shrinking support for both changes. For the sixteen directions one can instead omit $U_9EEE$ altogether at additional error $O(\beta_{\rm bare}^{-1/2})$ by [the triple estimate](local_covariance.md#4-the-pure-equation-triple). The exact inverse of the chosen finite change always uses that same choice.
