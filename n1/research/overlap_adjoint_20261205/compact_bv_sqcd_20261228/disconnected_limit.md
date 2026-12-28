# A conditional pure construction for all compact Lie groups

Use the local folded action of [Component sum](component_sum.md), zero theta angles, all four AP spin signs and the choices of [Blocking](component_blocks.md) with the common grids and the successive limits of [Connected groups](connected_groups.md). Write $H=G^0$ and $F=G/H$. A tuple of components is a homomorphism from $\mathbb Z^4$, specified by its four ordered generator images. Put
$$
           K=\ker(F\longrightarrow\operatorname{Aut}(Z(H)^0)),
       \qquad \mathfrak A_K=\operatorname{Hom}(\mathbb Z^4,K).
$$
Take the torus coupling of [Torus backgrounds](component_torus.md), one fitted real parameter per component orbit of simple copies, and make the same regulator, counterterm and normalization choices in matched copies. All statements with a simple factor are **conditional** on the analytic inputs to Connected groups, [Vacuum multipliers](vacuum_multipliers.md), Blocking and the field constructions cited below. For a toral or finite identity component only the finite identities and the weak torus limit are needed.

## 1. Result and observable class

Let $(\mathcal H_H,\Omega_H)$ denote the connected construction, **including** its kernel sum and its Maxwell factors. Write $U(f)$ for its component action, a genuine unitary action on the connected gauge-invariant space. Denote by $\mathcal H_H^F$ the simultaneous fixed space. There are bounded even operators $T_a$, belonging to the abelian algebra of vacuum multipliers of $\mathcal H_H$, such that, with $a^{[\mu]}$ denoting replacement of entry $\mu$ by the identity,
$$
 \begin{gathered}
     T_{\mathbf1}=1,\qquad T_a=0\quad(a\notin\mathfrak A_K),\qquad
     |T_a|\le T_{a^{[\mu]}}\le1,\qquad
     U(f)T_a U(f)^{-1}=T_{faf^{-1}},\\
     T=\sum_{a\in\mathfrak A_K}T_a,\qquad
     0\le T\le |\mathfrak A_K|,\qquad
     1\le c=\langle\Omega_H,T\Omega_H\rangle\le|\mathfrak A_K| .
                                                                    \tag{1}
 \end{gathered}
$$
All $T_a$ are identity on the Maxwell tensor slot in the sense $T_a=T_a^{\rm ss}\otimes1$. The physical local representation of the full group is
$$
       \boxed{\displaystyle
        \mathcal H_G=\mathbf1_{(0,\infty)}(T)\mathcal H_H^F,\qquad
        \Omega_G=c^{-1/2}T^{1/2}\Omega_H .}                         \tag{2}
$$
It has the restricted Poincaré action, positive cone, local observable algebra, invariant energy domains, common four real supercharges and supersymmetric vacuum of section 5. The normalized local expectation is
$$
       \omega_G(B)=c^{-1}\langle\Omega_H,T[B]_H\rangle              \tag{3}
$$
for $G$-invariant Euclidean words translated into the positive half. This describes the limit of the original unconditioned normalized Haar integral on the stated sequence. The operators in (1) need not be projections. Their numerical values in a multiple-vacuum theory are dynamical data.

Use on a bounded contractible region the **invariants of the connected local algebra**. Start with any finite word of $H$-invariant labels, in a parallel component frame, and average its **whole** tensor over $F$. At finite spacing one may equivalently use component transport from the sites to a common point inside the region. It is independent of the paths there on supported fields. This includes products of separately invariant fields and singlet contractions of noninvariant factors at different positions. In particular (2) describes the cyclic space for this algebra. No assertion that pointwise invariant single insertions alone generate every such contraction is needed. The continuum limits of the connected external products include all internal contacts in each factor's prescription. Mixed real-time local operators, and the separate mixed Euclidean prescription, are addressed in section 5. A line that winds around a periodic lattice is not among these local tests.

## 2. The two normalizations

Use $I_a$ for the original empty or marked conditional integral of Component sum (4). At each lattice let
$$
                 w_{a,N}(B)=I_{a,N}(B)/I_{\mathbf1,N}(1).
                                                                    \tag{4}
$$
No individual twisted vacuum appears in a denominator. For local words in a common frame use (4) before averaging to obtain $G$ invariants. Let $R_N$ be [Component reflection (6)](component_reflection.md), $J_{a,C,N}$ the semisimple integral in Blocking. At fixed period the explicit recipe, for a product $B=B_S B_T$ in semisimple and torus labels, is
$$
 \begin{split}
   \lim_N I_{a,N}(B)/R_N
     &=|\Gamma|^3 \frac{|H^0_a(\Gamma)|}{|H^1_a(\Gamma)|}
                  \sum_{\substack{[C]\in\mathfrak C_a\\ [C_T]=0}}
           \left(\lim_N \frac{J_{a,C,N}(B_S)}
                                   {J_{\mathbf1,1,N}(1)}\right)
                        \omega_{T,D}(B_T),\qquad  a\in\mathfrak A_K .
 \end{split}                                                        \tag{5}
$$
The left side is zero for $a\notin\mathfrak A_K$. Here $\omega_{T,D}$ is the normalized AP Maxwell prescription at this period, the sum is zero if the lifting obstruction is nonzero, and labels regrouped from a different order carry the exterior signs. To see (5), multiply the exact expansion of Component sum (7) by the determinant and Haar ratios of Torus backgrounds and use the fixed-period bounds of Blocking, including for charged words. The finite number of classes is independent of the depth. The admissible parameter and depth selections are those of Connected groups for the finite lists of matched types. Take simultaneous further subsequences for all the entries of (5) using the finite-seminorm bounds. The sublist prescriptions always use the same coefficients.

For $a=\mathbf1$ the prefactor is one and the allowed terms are precisely $\Gamma_0^6$ with $\Gamma_0=\ker(\Gamma\to Z(H)^0)$ in the connected-center covering of Component sum (1). In particular $I_{\mathbf1,N}(1)/R_N\ge1$ already at finite cutoff by the positive untwisted term and the nonnegative physical Pfaffians. Use this limit on the empty word to divide every entry in (5). The reference after division is the **connected** $H$ law and $w_{\mathbf1}(1)=1$. The second division, by $c$ in (3), then normalizes the remaining component sum. The factor $|F|^{-3V-1}$ of Component sum (4) cancels exactly. If one uses conjugacy representatives instead, each term requires its full orbit size.

For a common frame in a lifted observation box, translation of the semisimple words means carrying the frame along. In that convention the selected forms are translation invariant. At the microscopic top, translation moves the seams and the cochain records together. A based component gauge returns them to the chosen seams, with frame fixed in the translated observation box. For small translations this uses only the region swept out by the change of seams away from the box. Its $H$ part is immaterial by connected gauge invariance. The physical stencils are translation covariant, with the common scalar correction of Blocking section 6. Thus mesh approximation gives translation covariance for the finite-period limits in the lifted chart. For four-space use fixed compact supports and fixed translates in successively larger interior charts. No global single-valuedness of a noninvariant label around a period is inferred.

## 3. From the four cut inequalities to (1)

First keep only semisimple words. For a commuting spatial triple $\boldsymbol b\in K^3$, Component reflection gives the positive kernel
$$
        w_{(\boldsymbol b,h^{-1}g)}
                         ((\mathcal R_\mu X)Y),\qquad
                   (g,X),(h,Y)\in C_K(\boldsymbol b)
                                     \times\{\text{half-words}\} .     \tag{6}
$$
The order follows by applying (1)–(2) there to $g^{-1}h$. Passing to (4) only changed the common positive divisor. For each coordinate axis in the selected fixed-period limit it follows that
$$
    |w_a((\mathcal R_\mu X)Y)|^2
       \le w_{a^{[\mu]}}((\mathcal R_\mu X)X)\,
          w_{a^{[\mu]}}((\mathcal R_\mu Y)Y).                       \tag{7}
$$
On the right the forms are positive in that half-space. In particular $0\le w_a(1)\le1$ by empty nonnegativity and repeated removal of a generator. Reinsert the torus using its common positive half-space Gram matrix. The signed reordering across a reflected product cancels on every nonzero even factor pairing. This tensors (6) with that Gram matrix and gives (7) for joint tests as well. One can extend (6) by zero to $C_F(\boldsymbol b)$: the matrix splits into cosets of $C_K(\boldsymbol b)$, with all entries between different cosets zero. If $\boldsymbol b$ itself has a component outside $K$, every entry in (6) is zero.

At increasing physical periods use (7) with $X=1$ and place a bounded support in an orthant away from all four cuts. After the first reflection, that product is still on the prescribed side of each unused cut. Repeat, once per nonidentity component. The bound involves at most sixteen copies of the original word in the untwisted $H$ system. Mirrors are disjoint across each used cut, and all contacts inside the original word keep its own prescription. The fixed support and seminorm estimates for this reference follow from Connected groups and the reflected-copy estimates of [Flux transfer](flux_transfer.md) section 6 in its constituent factors. To be explicit for a connected quotient at finite physical period, expand it into its finitely many center terms as in (5) at $\mathbf1$, use the bound at each factor class from the at-most-eight-copy argument there and its positive common divisor, then use Fourier expansion for joint tests. Thus $w_a$ have fixed seminorm bounds independent of the selected periods. Take further common limits on dense countable tests, hence on all fixed tests. The forms on four-space are translation invariant, satisfy (6)–(7) for all axes and have the connected $H$ form at $\mathbf1$.

For clarity, the proof of [Vacuum multipliers](vacuum_multipliers.md) sections 2–4 now applies with the induction count equal to the **number of nontrivial generators**. Its reference assumptions hold on the connected quotient because its Hilbert space is a central support in the original tensor product, with cyclic vacuum and the restricted energy estimates, field commutation, signed rotations and vacuum projection of Connected groups (5). With the Maxwell factor withheld the same statements hold on the semisimple product. For each $a$ choose a nontrivial generator, rotate that direction to the time axis and apply (7) and the induction hypothesis. This defines a contraction $T_a$ by
$$
                w_a((\mathcal R_4 X)Y)=\langle[X],T_a[Y]\rangle
                                                                    \tag{8}
$$
initially for the rotated functional. Translation of a slab through the cut gives commutation with heat evolution and with each bounded heat-sandwiched field, as in (6) there. On zero energy the local compressions generate an abelian algebra with cyclic vector. The contraction is multiplication there, and its extension to the full space commutes with the fields, Lorentz action and supercharges. The vacuum projection of the word is invariant under proper signed rotations with its tensor labels rotated. This proves that the rotated functional agrees with the original one. Reapply (7) on every axis on the vacuum algebra to get the absolute-value bound of (1). This step proves that an already trivial axis makes the multiplier positive. It does not assume positivity for a tuple all of whose entries are nontrivial. The limiting forms including the torus have precisely $T_a^{\rm ss}\otimes1$ by the common tensor factor and density. Temperedness follows from the reference estimates with this bounded multiplier or the same large-box form of the reflected-copy bound.

At fixed $\boldsymbol b$, sum (6) over $g,h$ with the same half-word. This gives $\sum_{f\in C_K(\boldsymbol b)}T_{(\boldsymbol b,f)}\ge0$. Summing over $\boldsymbol b$ and using the contraction bound proves the operator inequalities for $T$. The normalization lower bound follows since all the individual empty values are nonnegative and the trivial one is one. Simultaneous conjugation at the base point changes the tuple and carries the component frame with it. At $\mathbf1$ this is a symmetry of the reference. A product of two representatives implements their product in $F$ because the discrepancy acts by $H$ gauge. Uniqueness of (8) now proves the covariance in (1). In particular $T$ is $F$ invariant.

## 4. Cyclic space and ultraviolet tests

For an invariant positive-half word the class map is $[B]\mapsto T^{1/2}[B]_H/\sqrt c$ by (8). Its range is dense in (2): first average the dense connected word classes by $|F|^{-1}\sum_f U(f)$, then take the closure of the image by the bounded positive square root. The same argument on bounded energy intervals and then in each graph norm gives the polynomial cores of [Connected groups (5)](connected_groups.md) for the indicated invariant algebra. Translation, proper spacetime symmetry, the graded locality relations of invariant observables and their energy bounds restrict. At any fixed support all inverse images of the finite average stay in the same support. Thus the argument for cyclicity on open regions and for localized charge products uses the same finite average and bounded multiplier.

One can perform a short-distance check **before** the final fixed-space projection. Write $T_H^0$ for the operator in Connected groups (5) on the simply connected and Maxwell product, $c_H$ its empty value. Extend $T$ by zero on the complement of that support. In that product the normalized reweighting for the invariant words is
$$
                   W=\frac{(T_H^0)^{1/2} T(T_H^0)^{1/2}}{c_H c}.
                                                                    \tag{9}
$$
It is positive, bounded and of vacuum expectation one. It belongs to the vacuum multiplier algebra there, since restriction to a central support with cyclic reweighted vacuum restricts that multiplication algebra: on the zero-energy representation it just restricts the underlying measure to a set with a positive density. Equivalently extend the commuting operators by zero on the invariant complement and use Vacuum multipliers section 3.

For a product of finitely many scaled disjoint lists on different copies, move them all to one fixed positive-time cell with its reflected cell disjoint. Write each class as its scalar short-distance expression times the vacuum plus the error of Vacuum multipliers (9) on that copy. Expanding the tensor product, every error term has at least one factor $M_{0,q}^{-14/5}$ and only fixed powers of the corresponding $P_q$ elsewhere. The common grids and finite set of types allow these powers to be absorbed as in that estimate. In particular the scaled connected two-point function of two different copies is negligible in the short-distance and running tests. Taking (9) between these vectors and the vacuum keeps these bounds. For a single simple factor the vacuum matrix element of $W$ in all the other factors is a positive bounded multiplier of expectation one, so Vacuum multipliers section 6 applies verbatim. In the common invariant subspace test an orbit of scalar mass fields or of currents by the sum in the matched bases divided by the square root of the orbit size. The cross terms just estimated give zero in the normalized leading test and the matching diagonal terms add. These sums are invariant because the metric contractions and the spin labels are carried into one another. This keeps a nonzero short-distance test and the running mass correlation on each simple orbit, under the same hypotheses as [Running](simple_running.md). There is no claim of observability of an isolated noninvariant label in (2).

If the connected zero-energy space is one dimensional, all $T_a$ are scalars and the **local expectation** on invariants is simply the restriction of the connected expectation. This follows from the multiplier statement and $c\ge1$. We have not assumed that dimension in constructing (2). The Maxwell sector before the last projection is the same independent free system, and its invariant stress tensor is retained even if it has no invariant vector in color.

## 5. One supersymmetry and its ghosts

Use the common positive algebra coefficient $A$ and the generators of Connected groups (7)–(9), including the Maxwell spin conversion. The semisimple supercurrent in each copy is built with the invariant metric, and the fits and its multiplicative normalizations are identical on matched copies. The Maxwell current is an orthogonal contraction as well. Consequently the graded sum of the supercharges commutes with $U(f)$ on its common domain. Indeed a graded interchange of copies carries the odd generator in one slot to the odd generator in the interchanged slot with the usual preceding parity factors, and the diagram transformations preserve the current. The local-current limit gives the equality on the cores, and boundedness on energy cuts gives it for the spectral extensions. The supercharges commute with all the multipliers in (1). Both the invariant projection and the range projection in (2) therefore reduce the charges with their adjoints. In particular on the restricted joint energy domain
$$
         \{Q_\alpha,Q_\beta\}=0,\qquad
         \{Q_\alpha,Q_\beta^*\}
            =A\left(\delta_{\alpha\beta}\mathsf H+
                                 \sigma^j_{\alpha\beta}\mathsf P_j\right),
         \qquad Q\Omega_G=Q^*\Omega_G=0.                             \tag{10}
$$
Here $\mathsf H$ is the physical energy. The smooth energy core, cone and localized products of charges are inherited by the proof of Vacuum multipliers (8). There is no independent translation ghost per orbit.

For the original independent-variable fields use the operations of Connected groups (10)–(11), and on the mixed real-time vertices use [Mixed fields](mixed_fields.md). For the mixed Euclidean products take the prescription of [Mixed extension](mixed_extension.md) and [Mixed Ward identities](mixed_bv.md), with (9) for the physical vacuum. Their estimates and identities apply to bounded vacuum multipliers, using the **unreweighted** probes to define the local coefficients. The compact approximating expressions are finite sums of connected-label words at the chosen approximation index. For the full gauge group average over $F$ and use (5) on these expressions first, then remove the approximation as there. Equivariance of the mixed prescription can be obtained directly in the recursion. Use the invariant finite-orbit choices of the reference fields, average the linear left inverses defining the local coefficient readings, and use invariant coordinate cutoffs. A conjugated left inverse still composes with the leading injection to the identity. Thus this averaging preserves the identities used to read and subtract fields. Each succeeding extension is equivariant by its formulas on shorter lists. The uniqueness of the normal contact coefficients then gives equivariance of the list operations. The same argument for the original prescription uses Blocking section 4.

More explicitly, let $Z$ be the normalized source functional in state (9), in the chosen prescription. One may keep covariant leg labels in a common frame and take each desired invariant contraction of its Taylor coefficients. For pointwise invariant sources it suffices to use invariant single labels. These close under the contact operations by equivariance. In general projecting each argument separately would discard some invariant tensors, so for the first convention apply the identities on the full equivariant family before contraction. The Ward action is the dual $L$ of the graded list operations of Mixed Ward identities (10)–(12), including numerical terms. It kills $Z$ by (10) and the separated exterior test with (9). With commuting global spinors $x,y$, odd global translations $\tau$ and all source and ghost coordinates denoted $j$, use
$$
 \begin{split}
 s&=x^\alpha L_{q_\alpha}+y^{\dot\beta}L_{\bar q_{\dot\beta}}
       +\tau^\nu L_{p_\nu}
       -A x^\alpha(\gamma_\nu C^{-1})_{+\,-;\alpha\dot\beta}
                          y^{\dot\beta}\partial^L_{\tau^\nu},\\
 S_{\rm src}&=\log Z+\sum_i(-1)^{|j^i|}j_i^*s j^i .
 \end{split}                                                       \tag{11}
$$
Here $C$ in the gamma expression is the spin matrix. Then $s^2=0$, $s\log Z=0$ and $(S_{\rm src},S_{\rm src})=0$. For the finite-jet realization of [Finite source actions](finite_source_bv.md) include the entire $F$ orbit of each seed at each finite step. The filtration and zero diagonals persist on the full lists and on separately invariant inputs, giving the finite QME there. No infinitesimal gauge ghost for a discrete component has been added. For the microscopic gauge equations on the group one uses the Lie ghosts of [BV](bv.md) in each chart with the finite averaging of Component sum. Equations (10)–(11) are physical limiting equations. They do not imply the vanishing of the microscopic off-shell breaking insertion.

## 6. Scope and two extremes

For $K=1$ only the tuple $\mathbf1$ remains and $T=1$. The projection by **all** of $F$ is still present. For $H$ a torus the only nonzero terms in (5) are commuting lifts in the torus correction test of Torus backgrounds. The local theory is the $F$-fixed Maxwell system, with its invariant supercharges. For $H=1$ this reduces to a one-dimensional local representation with zero generators and the finite count in Component sum section 4. These assertions do not need the conditional simple-group estimates.

For $F=1$ formula (2) is exactly Connected groups (5). For a direct product by a finite group acting trivially, every $T_a=1$ and the factor counting commuting tuples cancels in the local ratio. Nontrivial extensions with trivial outer action can instead supply center flux, as in Component sum section 5.

The result is for the stated zero-angle action and the local algebra. It leaves open uniqueness of the limits, the dynamical values of the sector multipliers, equivalence with other bare actions and the sectors of nonlocal line and surface operators. Dynamical matter charged under several factors does not have the conditional product argument used here.
