# Products of localized current integrals at one spatial radius

## 1. Results and choice of limit

Use the hypotheses of [Local relativistic fields](simple_wightman.md). We include the stress tensor as well as both supersymmetry currents. In the Euclidean component convention continued to real time, take
$$
 \begin{array}{c|c|c}
   \text{current } j_\mu & T & [T,\phi_V(f)\} \\ \hline
       J_{\mu\alpha} & Q_\alpha & \phi_{\mathsf q_\alpha V}(f)\\
       \bar J_{\mu\dot\alpha} &\overline Q_{\dot\alpha}
                      & \phi_{\bar{\mathsf q}_{\dot\alpha} V}(f)\\
       \Theta_{\mu4} & -H & \phi_{\partial_4 V}(f)\\
       \Theta_{\mu l},\quad 1\le l\le3 & -i P_l &\phi_{\partial_l V}(f).
 \end{array}                                                        \tag{1}
$$
Here $\partial_4=i\partial_t$ on real-time fields, and the bracket is graded. Write $X_R(t)=\phi_{j_4}(t,\chi_R)$ as an operator distribution, where $\chi_R(\mathbf x)=\chi(\mathbf x/R)$, $\chi$ smooth compact and one on the unit ball. Take $A_0,\ldots,A_n\in\mathcal P_{\rm loc}$ and any choices $j^{(i)}$ from (1).

* The localized bracket on a fixed bounded region agrees **exactly** with (1) for sufficiently large $R$ and **any** time test of integral one in the prescribed time interval.
* For each $\tau>0$ we give smooth joint tests $G_{R,n}$, of integral one and supported in $[-\tau,\tau]^n$, with
$$
 \begin{split}
 &\int G_{R,n}(\mathbf t)\,
        A_0 X_R^{(1)}(t_1) A_1\cdots X_R^{(n)}(t_n) A_n\Omega
                                                       \,d^n t\\
 &\hspace{35mm}=
        A_0 T_1 A_1\cdots T_n A_n\Omega+O_{k,L}(R^{-L})              \tag{2}
 \end{split}
$$
in every $\|\cdot\|_k$ of Point fields, for **each** $L>0$. All the charges have the **same spatial radius**. The tests are products in successive time gaps. They work for every fixed finite word, including all the terms of a given supersymmetry anticommutator. The order on the left is the displayed operator order with no time ordering.
* There is also a version with independent smearing in each time, using a different time profile for each position in the product. Thus (2) can be taken as a limit of ordinary products of local operators. The independent profiles depend on the position counted from the left, with no dependence on the other radii, current components or energy norms.

We use [Locality Theorem 2](../overlap_locality_dec26.md) and the time filter of [Norm charges Lemma 2](../overlap_norm_charges_dec26.md) at the revision of Start. In Norm charges Theorem 2 the radii in products were taken very far apart. Here we move all the localized currents past the fixed **fields**, retaining the order among the currents. A positive-energy estimate in the gaps then replaces a bound for moving one cutoff past another. The profiles are complex. In particular we approximate adjoint charges by the corresponding conjugate **current components** of (1) with the indicated coefficients, using the same filter direction. Taking the adjoint of a smeared operator would conjugate that filter and can spoil the result.

## 2. Exact local action

Here are the details justifying the use of the local result for arbitrary fields and for $\Theta$. On $\mathcal D_\infty$ the real-time derivations on the right of (1) are those of [Point fields](simple_operators.md) (7), (10) and [Charges](simple_charges.md) (3). The currents are conserved on separated Euclidean tests. The corresponding field equations on real-time insertions hold on $\mathcal D_\infty$ by point continuation. Improvements, including those in [Flux](simple_flux.md) (9), are kept in the specified currents.

Take a field $V$ with spatial test $g$ supported in $|\mathbf x|<\rho$ and spectators at ordered Euclidean times with a positive margin on both sides. Write $\sigma_1,\sigma_2$ for the current and field times in Euclidean variables, $t_i=i\sigma_i$ in real variables. In the strip between spectators form $F_<$ by putting $j_4(\sigma_1,\chi_R)$ before $V(\sigma_2,g)$ when $\operatorname{Re}\sigma_1<\operatorname{Re}\sigma_2$, and $F_>$ by putting it after with the graded sign in the other region. Define $S_<,S_>$ in the same way with $\sum_l j_l(\sigma_1,\partial_l\chi_R)$ in place of the time component. These are analytic matrix elements. By conservation $\partial_{\sigma_1}F_\lessgtr=S_\lessgtr$.

The latter two $S$ functions are parts of a single analytic function across the boundary where
$|\operatorname{Im}(\sigma_1-\sigma_2)|<R-\rho$. Indeed these boundary points have a real spacelike middle gap, with interior gaps on both sides. Section 5 of Local relativistic fields gives exactly the equal germs, also when the common real Euclidean time of the two fields varies within the strip. The spatial tests are compact with their two supports separated. On every compact subset with a strict margin the neighborhoods of continuation may be taken uniformly by a finite cover. Integration in $\sigma_1$ therefore gives extensions of both $F$ functions, separately, through that same region. For instance one can start from a point to the left or right of the equal-time line and integrate the common $S$ along horizontal segments, locally using a fixed starting point. For each $\sigma_2$ the permitted rectangle is simply connected.

For **real Euclidean** times $\sigma_1<\sigma_2<\sigma'_1$, the plateau equal to $\chi_R$ between $\sigma_1,\sigma'_1$ has flux
$$
       F_<(\sigma_1,\sigma_2)-F_>(\sigma'_1,\sigma_2)
                              +\int_{\sigma_1}^{\sigma'_1} S(u,\sigma_2)\,du .
$$
It is the insertion of the transformed field in (1) by Flux and Translations. Smooth the plateau first and take the endpoint limit away from all the fields. It follows that the **difference of the two extensions at the same point** is that transformed insertion, independent of $\sigma_1$. Continue this identity, first on a neighborhood of the real Euclidean set and then to $\sigma_i=-it_i$ in the rectangle. The real boundary values are the actual products as distributions, by section 2 of Local relativistic fields.

For $\operatorname{supp} f\subset\{|t|+|\mathbf x|<\rho\}$, $R>2\rho+\tau$ consequently suffices for
$$
    [X_R(h),\phi_V(f)\}=\left(\int h\right)[T,\phi_V(f)\},
                 \qquad \operatorname{supp}h\subset[-\tau,\tau].    \tag{3}
$$
One first applies the argument to tensor tests and then uses smooth partitions and continuity. The result on the common domain follows from the Euclidean spectator core there and the energy bounds. The Leibniz rule proves (3) also with any polynomial $A$ in this same region, and the result stays in the region. Repeated right sides with different $T$ also preserve that support. Nothing in this proof requires $j$ odd. The stress-tensor column uses precisely the constant flux equality of Translations. In particular for every fixed $h$ of integral one, the brackets on local observables have the exact algebra, even if $X_R(h)\Omega$ is large.

## 3. A small-momentum estimate from the equal-time anticommutator

For a local odd polynomial $C$ supported in $|t|+|\mathbf x|<\rho/2$, with adjoint restriction $C^\dagger$, define
$$
  a(\mathbf y)=\langle C\Omega,U(\mathbf y) C\Omega\rangle
       +\langle C^\dagger\Omega,U(-\mathbf y) C^\dagger\Omega\rangle ,
       \qquad U(\mathbf y)=e^{-i\mathbf y\cdot\mathbf P}.
$$
By vacuum translation invariance this is the expectation of the **anticommutator** of $C^\dagger$ and the spatial translate of $C$. It is continuous, bounded by $M=\|C\Omega\|^2+\|C^\dagger\Omega\|^2$, and supported in the closed ball of radius $\rho$ by graded locality. Its spectral measure is the sum of two positive measures, the first the spatial spectral measure of $C\Omega$, the second the reflection of that of $C^\dagger\Omega$. The sum has density bounded by $(2\pi)^{-3}(4\pi/3)M\rho^3$ by Fourier inversion. Therefore
$$
       \|\mathbf1_{\{|\mathbf P|\le\lambda\}} C\Omega\|
           \le (4\pi/3)(2\pi)^{-3/2} M^{1/2}(\rho\lambda)^{3/2}.    \tag{4}
$$
This uses no mass-gap estimate or discreteness of the spectrum. In particular it handles the entire $H=0$ subspace by the cone.

Write $E_\lambda=\mathbf1_{[0,\lambda]}(H)$. The expression $E_\lambda\phi_B(0)\Omega$ denotes a genuine vector by Point fields (1). Apply (4) to an odd field smeared with a fixed test of integral one. On the cone at small energy its Fourier multiplier has modulus at least $1/2$, so for $0<\lambda\le1$
$$
         \|E_\lambda\phi_B(0)\Omega\|\le C_B\lambda^{3/2}
                            \quad(B\text{ odd}).                     \tag{5}
$$
The constant can be increased to include the rest of this energy interval by (1) of Point fields. For any field the same norm is bounded there, and for a derivative it is $O(\lambda)$ by the cone. By Flux (9) and zero vacuum term, the components of $\Theta$ are linear combinations of $qJ$ and first derivatives of $R_\mu$. Inverting the four $t^\nu$ is allowed. By (10) of Point fields the charge on the projected vector of $J$ costs at most $C\lambda^{1/2}$, so
$$
          \|E_\lambda\phi_{\Theta_{\mu\nu}}(0)\Omega\|
                        \le C(\lambda^2+\lambda)\le C'\lambda .     \tag{6}
$$
The identity used in (6) is in the centered classes with the number in the mixed-current law **zero**. A nonzero numerical term in this relation would have to be retained in the projection. Equations (5)–(6) supply a uniform exponent one for all of (1).

## 4. The one-sided time filter

For clarity use the explicit filter of Norm charges with the following parameters. Here $b\ge1$, $\lambda=e^{-b}$, $m=b^2/\lambda$, $d>0$ is the allowed time radius, and $a_l=(d/\zeta(4/3))l^{-4/3}$. Use the plus Fourier convention. Let
$$
 \begin{split}
      F_{b,d}(z)=\widehat\eta_{b,d}(z)
      &=\left(\prod_{l\ge1}\frac{\sin(a_l z)}{a_l z}\right)
                       \frac{\cos\sqrt{mz-b^2}}{\cosh b}.
 \end{split}                                                        \tag{7}
$$
The cosine of a square root is entire in its argument. The product converges locally uniformly and is bounded by
$e^{d|\operatorname{Im}z|+1-c_d|z|^{3/4}}$ by using the factors with $a_l|z|\ge e$. The other factor costs at most $2 e^{\sqrt{m|z|}}$ by the triangle inequality for the exponent. Thus (7) is the transform of a smooth function supported in $[-d,d]$ by the Paley–Wiener theorem. Its integral is one. The two real regimes on **positive energy** give
$$
 \begin{array}{ll}
      |F_{b,d}(E)|\le1 & (0\le E\le\lambda),\\
      |F_{b,d}(E)|\le C_{d,N} e^{-b}(1+E)^{-N}
                                                    &(E\ge\lambda).
 \end{array}                                                        \tag{8}
$$
At negative energy the factor can instead grow. By maximizing $\sqrt{m|E|}-c_d|E|^{3/4}/2$ and integrating the remaining decay, for each $l$
$$
      \|\eta_{b,d}^{(l)}\|_1\le C_{d,l}\exp(C_d m^{3/2}).            \tag{9}
$$
The much smaller (8) will suffice for the gap prescription.

Write $B_R=\phi_{j_4}(0,\chi_R)$ for the sharp-time form and take $R\ge 1$. Fix $s>5$, for example $s=7$. From Point fields (8), with exponent less than $5$, the absolute double sum of the norms of the blocks of $(1+H)^{-s} B_R(1+H)^{-s}$ is at most $C_s R^3$. Indeed $2^{5\max(l,l')-s(l+l')}$ is summable, and spatial integration costs $\|\chi_R\|_1=R^3\|\chi\|_1$. In particular for every fixed $k$
$$
 \begin{split}
   \big\|(1+H)^k F_{b,d}(H) B_R(1+H)^{-s}\big\|&\le C_{k,d}R^3,\\
   \big\|F_{b,d}(H) B_R\Omega\big\|_k &\le C_{k,d} R^3 e^{-b}.       \tag{10}
 \end{split}
$$
The first estimate follows by multiplication by $(1+H)^{k+s}F_{b,d}(H)$ which is uniformly bounded for $b\ge1$. For the second use (5)–(6) after spatial integration at $E\le\lambda$ and the rapid bound (8) above it. This argument uses only a bounded map between weighted spaces for $B_R$. In particular it takes no product of two sharp-time forms without an intervening spectral multiplier.

## 5. Smearing the successive gaps

Take $b=b(R)=1+(\log R)^2$, $d_l=2^{-l}\tau$ and
$$
          G_{R,n}(t_1,\ldots,t_n)
            =\prod_{l=1}^n\eta_{b,d_l}(t_l-t_{l-1}),\qquad t_0=0.    \tag{11}
$$
These functions are smooth compactly supported as stated in section 1, by the triangular change of variables of determinant one. The integral is one. They do not depend on the current choices or the $A_i$.

Use (3) to move every localized charge to the right of the fixed fields, keeping the relative order of the charges. In this expansion a charge either acts on a field product, leaving its global graded derivative and consuming that time variable with coefficient one, or passes it with the grading sign. A charge moved past a field product can remain on the right of **all** fields. For example, for two charges, first expand $X_2 A_2$, then $X_1$ past the resulting field factors; $X_1$ is never moved through $X_2$. Continue from the right in this way. This is an identity for tensor tests before imposing (11). By the energy bounds fixed finite products are continuous on joint compact tests, so the expansion holds for (11) as well. The support condition of (3) can be imposed on a slightly larger box for this argument. Every field factor produced is a fixed local polynomial independent of $R$.

In the term with no charges left, the integral is the same expansion with just the global charges since all $T_i\Omega=0$. This gives the desired vector. For every other term the residual charges have indices $i_1<\dots<i_r$, $r\ge1$. Their time dependence on the vacuum before integration is
$$
  e^{it_{i_1}H}B_R^{(i_1)} e^{i(t_{i_2}-t_{i_1})H} B_R^{(i_2)}
                 \cdots e^{i(t_{i_r}-t_{i_{r-1}})H}B_R^{(i_r)}\Omega.
$$
It is a distribution in these times. By (11) its integral is exactly
$$
           D_1(H)B_R^{(i_1)}D_2(H)B_R^{(i_2)}
                              \cdots D_r(H)B_R^{(i_r)}\Omega,
       \qquad D_a(E)=\prod_{l=i_{a-1}+1}^{i_a}F_{b,d_l}(E),
                              \quad i_0=0 .                         \tag{12}
$$
The unused gaps after $i_r$ integrate to one. To justify the identity insert bounded spectral projections in every gap, take the ordinary integrals and then remove the projections. The distributional convergence is the band proof in section 2 of Local relativistic fields. On the right use the weighted bounded maps of (10) and convergence in all energy norms at the vacuum end, successively. This proves the formula without a formal interchange of undefined operators.

Every $D_a$ uses at least one factor and obeys (8) with constants depending on $a,n,\tau$. Thus (12) is $O_{n,k}(R^{3r}e^{-b})$ in every energy norm by (10), starting at its rightmost factor. Applying the fixed polynomial in front merely requires a higher norm by Point fields (2). Summation over this finite expansion proves (2), since every fixed power times $e^{-(\log R)^2}$ decreases faster than any inverse power.

## 6. Ordinary products with a different profile at each position

Use instead $G_{R,n}(\mathbf t)=\prod_{l=1}^n\eta_{b_l,\tau}(t_l)$ with
$$
                 b_1=1+(\log R)^2,\qquad b_{l+1}=e^{3b_l}.          \tag{13}
$$
Every surviving term in section 5 is now an ordinary product on $\Omega$. Its **last** position $j$ has vacuum error at most $C_k R^3 e^{-b_j}$ by (10). For each earlier surviving position $l$ use Point fields (2) and (9), costing $C_k R^3\exp(C_\tau b_l^3 e^{3b_l/2})$ and a fixed increase of the input energy order. The number of positions is fixed and
$$
           \sum_{l<j} b_l^3 e^{3b_l/2}=o(b_j)
                          \qquad(R\longrightarrow\infty).
$$
The result again proves (2). No hypothesis on the commutator of two overlapping localized currents is needed. The scales in (13) are very large and this prescription is intended as an existence argument. With (11) all gaps use the **same** $b$.

## 7. Supersymmetry ghost test and limits of the result

In the conventions of (1) let $D_{\rm st}=x^\alpha Q_\alpha+y^{\dot\beta}\overline Q_{\dot\beta}+\tau^\nu T_\nu-a x^\alpha t^\nu_{\alpha\dot\beta}y^{\dot\beta}\partial^L_{\tau^\nu}$ on the graded tensor product of polynomial states with the ghost algebra. Here $\tau^\nu$ denotes odd ghosts, distinct from the support parameter $\tau$. The two spinors commute. $D_{\rm st}^2=0$ by [Charges](simple_charges.md), with the right spin and translation convention of (1). The ghost term affects no energy norm. At each fixed total ghost degree apply (11) to the successive slots of a word in $D_{\rm st}$, taking the pure ghost term in any slot to be time independent. The argument for (12) still applies to every subset of charge slots. On local vectors the integrated square therefore tends to zero faster than any inverse power in each graph norm. Equivalently the localized mixed anticommutator in (2) gives the translation generator, with the same coefficient as in [Physical BV](simple_bv.md) (7). On local **derivations** (3) gives exact cancellation already for large finite $R$.

The theorem does not assert norm convergence of powers of one identically smeared charge. It does not assert operator-norm convergence on the full Hilbert space, nor convergence of the adjoints of the one-sided approximants. The distinction is substantive. For example (7) at $-E$ contains $\cosh\sqrt{mE+b^2}/\cosh b$. The argument of (10) cannot bound that multiplier uniformly. See also the lower bounds in Norm charges Proposition 2. Spacelike localization proves a commutator identity for every allowed time test. The choice of tests for convergence of state vectors requires additional spectral information.

[Finite checks](check_charge_profiles.py) exercise the filter inequalities, the gap integrations including omitted positions, and the product with inserted local fields. The checks are finite algebra and support calculations, separate from the hypotheses on the currents.
