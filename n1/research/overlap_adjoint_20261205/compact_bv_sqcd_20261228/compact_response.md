# Chiral probes from the matter representations of a compact group

Which gluino bilinears should accompany a holomorphic scalar word? For one simple group there is a single subtraction of indices. For products, the answer at the first possible Yukawa degree is a finite matching problem. We derive it in the original interacting [compact integral](regulator.md), including the D potential. We prove strict positivity of the selected coefficient, positivity of an ordinary word at all sufficiently large soft masses with the prescribed bare coupling, and a polynomial response at every positive soft mass. The test functions can be supported in separated regions. [The calculator](chiral_probe.py) implements the rule for arbitrary charge graphs or products specified by highest weights.

## 1. Model, sectors and observables

Use a compact connected group $G$ with Lie algebra
$$
              \mathfrak z\oplus\bigoplus_{i\in I}\mathfrak g_i
$$
in its central and nonabelian simple ideals, and real orthogonal matter $W=\bigoplus_{b\in J} W_b$ split into irreducible real summands. Identical copies may be grouped. The actual representations have to descend to the group. Write $d=\dim G$, $n=\dim W$. Take the unfiltered [Regulator (7)–(10)](regulator.md#3-vectorlike-sqcd-with-exact-chiral-columns) at zero superpotential, $g>0$, $t>0$, $y_+=y_-=y>0$, four antiperiodic spin cuts and zero angle.

Fix a smooth bundle on the unit four-torus whose indices in the indicated real colors are
$$
       \nu_{\mathfrak g_i}=2A_i,\quad \nu_{W_b}=2L_b,\qquad
                 A_i,L_b\in\mathbb Z_{\ge0},\quad
                 A=\sum_i A_i,\quad L=\sum_b L_b.                     \tag{1}
$$
The center has zero adjoint index and no free zero modes. Reversal of all signs can be treated by reversing chiralities and conjugating the scalar word. The case of different signs in different charged summands is outside this statement. In a real irreducible the constituents of its complexification are either identical or conjugate, with equal indices. They are paired by the real spin structure when conjugate. Neutral singlets have zero index.

Use the indicator of the index list (1) in the numerator. It is locally constant on the gapped support. A finer sector may be used if it includes an open neighborhood of the samples constructed below with the indicated indices. For example use a fixed quotient flux as in [Chiral sectors](simple_chiral.md). Smooth sampling at sufficiently fine mesh realizes (1) by [Minimal kernel](minimal_kernel.md). With the index indicator there is no need to infer a simultaneous trace equation from a gap. To label the entire support by bundle invariants one can impose the simultaneous cap in [Common index](common_index.md). The same calculation works in a lifted center background acting trivially on all matter.

For $S\subset I$ write $P_S$ for the orthogonal color projector onto those ideals, and set $P_T=1-P_S$, where $T=I\setminus S$ for the simple factors and **the center always goes into $P_T$**. These projectors commute with the adjoint transport. Set
$$
  \begin{aligned}
    Q_b(c)&=\tfrac12\sum_x c_x\,\phi_{b,x}^T\phi_{b,x},\\
    B_+(a)&=\tfrac12\sum_x a_x L_\lambda(x)^T C P_+ P_S L_\lambda(x),\\
    B_-(a')&=\tfrac12\sum_x a'_x L_\lambda(x)^T C P_- P_T L_\lambda(x),\\
    O&=\prod_b Q_b(c_b)^{L_b}
                  \prod_{\ell=1}^u B_+(a_\ell)
                  \prod_{\ell=1}^v B_-(a'_\ell).
  \end{aligned}                                                       \tag{2}
$$
Here the scalar transpose is the complex bilinear extension of the real metric. On pairs it gives twice the meson trace before the factor $1/2$. Each profile is sampled from a fixed nonnegative continuous function positive on an open set. These open sets may all be different. Powers with exponent zero mean one. $L_\lambda=\lambda+X_\lambda$ fixes all same-site contacts.

Write $H(y,t)$ for the **undivided** integral of $O$ with the indicator in (1). For fixed $g$ and tests, on all sufficiently fine even meshes the choice of section 2 gives
$$
 \boxed{\quad H(y,t)=y^{2L}\sum_{\ell=0}^{2dV} h_\ell(t)y^{2\ell},
             \qquad h_\ell(t)\in\mathbb R,\qquad h_0(t)>0\quad (t>0).\quad}   \tag{3}
$$
Furthermore, at every fixed $y>0$, including $y=g/\sqrt2$,
$$
       \lim_{t\to\infty} t^{nV+2L} H(y,t)=y^{2L}h_\infty,\qquad
                              h_\infty>0 .                            \tag{4}
$$
The ordinary word is thus positive at all sufficiently large $t$ and nonzero outside a discrete set of positive $t$ at this exact coupling. For each $t>0$ the exceptions in positive $y$ are finite. The mass and Yukawa parameters have distinct conclusions. Section 5 gives an insertion guaranteeing strict positivity at every $y,t>0$.

## 2. The matching rule

Join simple factor $i$ to block $b$ when its Lie algebra acts nontrivially on $W_b$. For a subset of factors $S$, write $N(S)$ for its neighboring blocks, and use $A(S)$ and $L(N(S))$ for the corresponding sums. Choose any maximizer
$$
       u=\max_{S\subset I}\big[A(S)-L(N(S))\big],\qquad
       v=L-A+u .                                                       \tag{5}
$$
The empty subset is permitted. Both numbers are nonnegative. Use this $S$ and these $u,v$ in (2). For later use put $J_S=N(S)$ and $J_T=J\setminus J_S$. Then
$$
                   A(S)=L(J_S)+u,\qquad L(J_T)=A(T)+v .             \tag{6}
$$
The selection rule [Regulator (10)](regulator.md#a-finite-axial-identity-including-the-yukawa-interaction) for the common charge $r$ of the scalars is $2rL+2(u-v)=2A+2(r-1)L$. The independent scalar rotations with the same charge on each respective matter spinor select the individual $\nu_{W_b}$.

To see what the maximum means, send an integral flow from the source to the factors with capacities $A_i$, to adjacent blocks with capacity $A+L+1$ per edge, and from blocks to the sink with capacities $L_b$. A minimum cut with $S$ factors on the source side must include their neighbors, and placing just those neighbors there gives capacity $A-A(S)+L(N(S))$. The minimum is $A-u$. An integral maximum flow exists by successive shortest augmenting paths, since the residual capacities remain integers and the terminal residual reachable set gives a cut of the attained value. For **any** maximizing $S$, equality with that cut forces the edges into the factors in $T$ and out of the blocks in $J_S$ to be saturated. No positive flow is sent backwards across that cut. Thus one can match all of $J_S$ into $S$ and cover all of $T$ from $J_T$, in units of quaternionic dimensions. A block charged only under the center has no simple edge and belongs to $J_T$.

This is sharp for (2) at Yukawa degree $2L$, even allowing general adjoint color profiles for the bilinears. Every matter zero slot must then be used by a Yukawa row, and those slots exhaust the $2L$ rows. At least $2A(S)$ positive gluino zero slots have to be supplied on $S$. At most $2L(N(S))$ are available from matter. Therefore at least $u$ positive gluino bilinears are necessary. The total axial charge then requires at least $v$ negative ones. A nonminimal matter kernel kills this degree outright. There is no analogous exclusion here for higher Yukawa degrees.

## 3. The first coefficient before scalar integration

Fix a link configuration with the indices in (1). Only even powers of $y$ occur by parity of the gluino variables, and each vertex uses one of just $4dV$ summed gluino letters. Degree below $2L$ vanishes for lack of matter zero slots. At degree $2L$ we may assume the matter kernel is minimal, since otherwise the answer is zero. All vertices then use positive matter zero modes, so they have positive spin chirality and the resulting odd coefficient is $P(\bar\phi)$ of multidegree $2L_b$ in its scalar arguments. We use $P$ to denote its polynomial continuation from the real form.

On the $S$ side exactly $2L(J_S)+2u=2A(S)$ positive gluino slots are available, even if every $J_S$ vertex points to $S$. Thus any extra zero pairs there give zero. At minimality all these slots must be used there. In particular no $J_S$ row with output in $P_T$ can contribute at this degree. The $J_T$ vertices have zero $P_S$ output by definition. Since the kinetic matrix splits over ideals and the tests have the stated projections, the surviving calculation factors into two even integrals on $S,J_S$ and $P_T,J_T$. One can simply set the unused $J_S$ cross rows to zero before extracting the coefficient. Real orthogonal changes of color basis preserve the doubled Berezin orientation by the spin multiplicity, and interchanging whole blocks of even dimension costs no sign.


On real scalar profiles $w$ the two factors are as follows.

* On $S$ use [Positive scalar response (4)](sqcd_response.md#2-the-chiral-zero-space-polynomial), with the positive adjoint and matter zero dimensions over $\mathbb H$ equal to $A(S)$ and $L(J_S)$. The matrix $X_0$ is the compression of the multiplier $(w^T dW(T_a))_a$ between those spaces, $a$ in $S$. The coefficient is nonnegative and is positive when $X_0$ is injective and the positive profiles compress strictly positively to the adjoint kernel.
* On $P_T$ use [Above equal flavors (2)–(3)](sqcd_excess.md#2-the-exact-sign-for-the-remaining-gluinos), with $A(T)$ in place of $dj$, $L(J_T)$ in place of the matter half-index, and $p$ extra adjoint zero pairs in quaternionic units. It is nonnegative. At $p=0$ it is positive if the corresponding $X_0$ is onto and each negative test compresses strictly positively to the image of $K X|_{\ker X_0}$, with that map injective. Here $X$ is the same multiplication with output **before** projection onto the positive adjoint zero space, and $K$ is the regular summed gluino covariance before $C$.

Those two algebraic formulas use only the common quaternionic spin structure, the circle relation, and the real-form cross $i X$ with reverse $iX^*$. In particular the toral gluino on the second side uses its regular free covariance. All empty determinants are one. This proves $P(w)\ge0$ for every real $w$, including at extra adjoint zero pairs. The other polynomial coefficients after scalar integration are real by the antiunitary spin symmetry, conjugation of the scalars in the real basis and evenness in $y$, as in [Positive scalar response section 3](sqcd_response.md#3-scalar-integration-without-dropping-the-d-interaction).

## 4. Realizing the two ranks and separated profiles

Choose a small ball for each active block with closure inside $\{c_b>0\}$. Choose additional balls in the positive sets of the individual negative tests, disjoint from all scalar balls. These choices are possible by taking finitely many distinct interior points. On the prescribed bundle use smooth minimal kernels. Strict compression of positive profiles to the smooth $S$ kernel follows from unique continuation. We give details of simultaneous control of the Yukawa matrices because with a product group **one scalar row can couple to several factors**.

Fix one irreducible complex matter constituent $R$. For the simple factors acting on it with nonzero adjoint kernels, put $R_i=(\mathfrak g_i)_{\mathbb C}$. In the scalar ball the multiplication map in [Independent kernel products (1)](kernel_products.md#1-local-interpolation-theorem) now has domain
$$
                 \bigoplus_i K_i\otimes K_R
$$
and output the **sum** of the corresponding Yukawa products in the same matter fiber, with the symmetric-square convention if $R=R_i$. In the latter case only that factor acts on $R$. In the other case the $R_i$ are pairwise inequivalent as representations of the whole connected group and all are inequivalent to $R$. The map is generically injective for the following reasons.

1. In the constant-rank proof take a relation for the sum, using the same finite smooth integrals for all its entries. Its variations have the same smooth dependence on the connection test. The row action is the simultaneous action of [Independent kernel products (2)](kernel_products.md#2-the-action-on-the-fibers) on these summands. The power and polarization proof there works on the finite sum of all distinct colors $R_i,R$, giving each special linear algebra separately.
2. Acting with the algebra of the $i$-th gluino slot alone isolates that summand, since it acts trivially on the others and the represented Yukawa row on it is nonzero. The spin-color defining representation has no invariant nonzero covector. All rows in that summand follow under the two special linear actions. Thus the full tensor vanishes on the diagonal separately for each $i$. The transverse derivative proof of sections 3–4 there applies to each of these identities with the same moving relation. It kills all components of the relation.
3. Intersect the open dense conditions for the finite list of constituents and balls. Scalar duals in the complexification of the independent real variables are independent for all copies. The invariant metric pairs contragredient components, which only permutes their available duals.

Consequently the positive zero-space matrices have arbitrary complex entries on each allowed rectangular block. On an equal adjoint block one can choose any symmetric matrix. The integral matching from section 2 gives full column rank on $S$ and full row rank on $P_T$. For rectangular blocks use separate basis positions for twice the matched units. For a symmetric adjoint block the columns are private to one factor, and have the same dimension as its rows. Use a diagonal matrix on just the selected rows, labelling columns by those same positions in the common kernel basis. Multiple identical copies allow independent choices. Full-rank minors of the two compressed matrices are therefore nonzero polynomials in finitely many complex scalar test parameters. Real scalar profiles attain both ranks by Zariski density. This argument uses complex ranks to witness full quaternionic rank on the real form.

On the $P_T$ side we also need the regular propagated columns to be detected by each negative profile. Use the point-source proof of [Above equal flavors section 3](sqcd_excess.md#3-making-all-the-compressed-profiles-positive), with point coefficients in their respective scalar balls. In detail, approximate the full-row-rank compression by finite sums, and add distinct points until the individual point multiplication maps have zero common kernel on the matter zero space of $J_T$. They separate it since each nonzero kernel vector has some nonzero irreducible component in its allowed ball, and each nontrivial such component is acted on without invariant vectors by the algebra in $P_T$. This includes characters acted on only by the center. Complex scalar rows separate components and Zariski density again realizes the simultaneous rank conditions in the real form. The free neutral constituents have no zero modes.

On the kernel of the compression, the sum of point sources is orthogonal to the entire $P_T$ adjoint kernel. Applying the reduced Dirac inverse gives a locally integrable spinor harmonic away from those points. If it vanished in one of the negative test balls, weak unique continuation on the connected punctured torus and local integrability would force the whole distribution to vanish. Applying the Dirac operator then kills every point coefficient separately, which is impossible on a nonzero input. Smooth the point sources inside the chosen balls. Openness of the finite rank conditions, convergence of the kernel subspace of a surjective matrix and smoothness of the Green kernel away from the points preserve all the stated properties.

Finally take the lattice samples. The chiral matrices converge by [Independent kernel products section 4](kernel_products.md#4-from-the-jets-to-independent-test-matrices). On smooth inputs, the lattice regular summed covariance times $a/(2i)$ converges in norm to the sampled reduced inverse by [Above equal flavors (6)](sqcd_excess.md), with no link modulation needed. The same follows for the finite smooth multiplication columns using the lattice zero frames. Thus the injectivity and strict profile compressions persist on sufficiently fine lattices. We have proved strict positivity of $P(w)$ at real profiles supported a positive physical distance inside the respective test regions, on a nonempty open set of positive gauge weight.


## 5. Scalar integration and the exact bare strength

Let $K_b$ be the real symmetric hopping matrix including $t$, $C_b$ multiplication by $c_b$ and $\xi_{ax}$ independent standard real normals. Define
$$
          R_b=K_b+g\sum_{ax}\xi_{ax}dW_b(T_a)_x .
$$
Use the **same** $\xi$ in every block. Fourier transformation of the D interaction then retains every cross term in the square of the total moment. Each $R_b$ has positive definite symmetric part and positive real determinant. The blockwise Gaussian identity of [Positive scalar response (6)](sqcd_response.md) gives
$$
  h_0(t)=\left(\prod_b L_b!\right)
    \int_{(1)} dU\,W_g(U)\,
       \mathbb E_{\xi,\eta}\!
       \left[\frac{P\!\left((R_b^{-T} C_b^{1/2}\eta_b)_b\right)}
                       {\prod_b\det R_b}\right] ,                    \tag{7}
$$
where $\eta_b$ are independent standard real normals and $W_g(U)$ denotes the full plaquette weight. All integrations are justified by the original Gaussian domination at $t>0$ before completing the squares. The common skew shift is onsite. Since the $K_b$ are nearest neighbor, the strict profiles $w_b$ in section 4 have $R_b^T w_b$ supported in $\{c_b>0\}$ at sufficiently fine spacing, for every $\xi$. Thus $w_b$ lie in the support of the indicated real Gaussian. Nonnegativity and strictness in (7) prove (3).

For (4) put $\phi=t^{-1/2}z$. The scalar measure costs $t^{-nV}$, the word costs $t^{-L}$ and the first allowed Yukawa term costs $t^{-L}$. All later terms are lower order. After these powers are removed, a fixed polynomial bound times $e^{-\|z\|^2}$ dominates for $t\ge1$ by positivity of the original scalar energies. The hopping and moment factors tend to one. Consequently
$$
     h_\infty=\left(\prod_b L_b!\right)
       \int_{(1)} dU\,W_g(U)\,\mathbb E_\eta
                     P\!\left((C_b^{1/2}\eta_b)_b\right)>0 .         \tag{8}
$$
The same support argument proves strictness. Holomorphy in $\operatorname{Re}t>0$ follows by Gaussian domination on compact subsets, so (4) gives the stated discrete exceptional set. If the hopping alone is uniformly positive on the selected closed support, the proof extends across $t=0$, including (3) at zero. There can then be only finitely many exceptional $t\ge0$ for any fixed $y>0$. Uniform positivity is equivalent on this compact set to absence of any nonzero parallel scalar in $W$, by the sum of hopping squares. It is generally false without the sector restriction.

Here is an exact reading of (7) at any prescribed positive couplings and mass. Use
$$
 B_2=K_G(\phi)+t\|\phi\|^2,\qquad B_4=\tfrac12 g^2\sum_x\|\mu(\phi_x)\|^2,\qquad
 \mathcal E=\left.
  \prod_{\ell=1}^{2dV}\frac{2L+2\ell-\partial_\tau}{2\ell}
    \exp\!\left[-(2nV+2L)\tau+(1-e^{-2\tau})B_2+(1-e^{-4\tau})B_4\right]
                                                        \right|_{\tau=0} .
$$
Here $K_G$ excludes $t$. This is a polynomial in the two energies. In the numerator at $e^\tau y$ change variables to $\phi_{\rm old}=e^{-\tau}\phi$. The extra exponential is exactly the change of the measure, scalar word and energy. Applying the displayed operator retains just the lowest power in (3), as in [Positive scalar response section 4](sqcd_response.md#4-selecting-the-response-at-fixed-y). Hence
$$
                    I_{g,y,t}(1_{(1)}\mathcal E O)
                                =y^{2L}h_0(t)>0 .                   \tag{9}
$$
Its degree can grow with the box. An ordinary chiral reading at every $t,y$ would require control of the remaining coefficients. For normalization by the **full untwisted vacuum** the large-$t$ denominator has strictly positive leading coefficient by [Regulator section 4](regulator.md#4-normalization-with-interacting-squarks). One divides only where the denominator exists. For a nonempty real matter space the original unfiltered model also has the [positive small-mass asymptotic](higgs_limit.md) at fixed positive couplings. No division by a fixed-index vacuum is meant here.

## 6. Examples and scope

* With one simple algebra, $S$ can be taken full if $A>L$ and empty otherwise. Thus $u=(A-L)_+$ and $v=(L-A)_+$. In a basic unit class $A=h^\vee$. For one real adjoint chiral, $L=A$ and the probe is just $Q(c)^{h^\vee}$. Its leading coefficient uses an invertible symmetric matrix from section 4. For three without superpotential, $L=3A$ and there are $2A$ negative bilinears. This statement uses the zero-superpotential action even in the three-copy example.
* One real vector of $SO(N)$ for $N\ge5$ in a lifted unit class has $L=1$, $A=N-2$. A single defining pair of $USp(2q)$ has $L=1$, $A=q+1$. The real seven of $G_2$ gives $L=1$, $A=4$, and the real 26 of $F_4$ gives $L=3$, $A=9$. A paired 27 of $E_6$ gives $L=6$, $A=12$. The [root calculation](lie_data.py) also checks real versus paired input. In quotient or flux sectors use the actual half-indices.
* For a torus the simple set is empty. All $L$ gluino bilinears have negative chirality and use the neutral free covariance. A realification of one charge-one character with line index one has $L=1$. A product of opposite unit fluxes on the 12 and 34 planes gives this index in [Common index](common_index.md).
* In $SU(3)\times SU(2)$ with a unit class on each, take one defining pair charged under the first and four charged under the second. Then $A=(3,2)$, $L_b=(1,4)$, and the maximum in (5) is two on the first factor. Both $u$ and $v$ are two despite $A=L$. For a **single bifundamental pair** instead, $L=2+3=5$ and it is adjacent to both. Now $u=v=0$.

Run these examples with zero-based factor labels.

```sh
python3 -I -B chiral_probe.py '[["A2",1],["A1",1]]' '[["paired",1,[1,0],[]],["paired",4,[],[1]]]'
python3 -I -B chiral_probe.py '[["A2",1],["A1",1]]' '[["paired",1,[1,0],[1]]]'
python3 -I -B chiral_probe.py --indices '[]' '[[1,[]]]'
```

For disconnected compact $G$ there is an immediate version in the sector of **trivial component holonomy**. Require the component links to be a pure vertex coboundary. Choose vertex component frames making all links take values in $G^0$, and average (2) with its index indicator over all such choices, transforming all the fields. The result is well defined because continuous frame choices in $G^0$ do not affect the word. This averaging also handles permutations of the simple ideals and matter blocks by components. The integral is the connected calculation with the inherited weight times $|\pi_0G|^{-3V-1}$. Indeed among $|\pi_0G|^{4V}$ link assignments exactly $|\pi_0G|^{V-1}$ have this form, and at fixed assignment every frame choice gives the same integrated answer by invariance of the measures and action. The positive open set persists for the inherited collar. No claim on other component holonomies follows.

[Replay](check_compact_response.py) compares the cut with exhaustive subsets, uses actual highest weights and tests the polynomial projection. The result concerns source coefficients at fixed cutoff. It does not imply positivity of an interacting SQCD measure, convergence of a four-dimensional chiral ring or a supersymmetry Ward identity.
