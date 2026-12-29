# Translation on every local field from the central inversion

## 1. The issue and the result

Use [Flux](simple_flux.md) and [Trace](simple_trace.md) under their hypotheses. Work in the physical four-space limit, before any assumption that it is invariant under supersymmetry or continuous rotations. We also use the local arguments of [Algebra section 8](../overlap_supercharge_algebra_dec25.md) and [Symmetry sections 3–5](../overlap_schedule_symmetry_dec26.md) at the revision of Start. We **do not** assume Lemma 1(b) of Symmetry on higher fields. In particular, color tensors with a component odd under an outer automorphism are allowed. A closure argument using only products of the two-letter metric singlets would face a difficulty on such tensors.

Let $\partial_b$ denote actual translation of every local field in direction $b\in\mathbb R^4$, so $(\partial_b O)(g)=-O(\partial_b g)$. Let $\mathsf p_b=b_\nu\mathsf p_\nu$ be the constant stress-tensor flux of Flux (3). We prove
$$
             \boxed{\ \mathsf p_b=\partial_b\ }                     \tag{1}
$$
as local actions on **all** physical local polynomial fields and their derivatives, with their scalar terms, hence on disjoint words beside any separated spectators. A local action is tested by pairing a shell around the indicated factors with the remaining factors. It need not yet annihilate the vacuum expectation on a product.

The argument will also give the rotation action on the local fields. At the origin this action integrates to $\operatorname{Spin}(4)$, and its restriction to the proper signed spin permutations agrees with the given one. In particular the extension used in (1) is tested by an exact finite symmetry. All these conclusions are conditional on the estimates for the interacting construction. They are independent of a choice of extremal state or a mass gap.

For an antisymmetric matrix $A$ put
$$
     \mathsf M_A E=\Theta_{\mu\nu}((Ax)_\nu\partial_\mu f)\,E         \tag{2}
$$
using the same shell convention as for $\mathsf p$. The associated current is conserved away from the insertions by symmetry and conservation of $\Theta$. It has zero action on the identity. We use the matrix $A_{\rho\sigma}$ with $A_{\rho\sigma}e_\rho=e_\sigma$, $A_{\rho\sigma}e_\sigma=-e_\rho$ and zero on the other two axes. In these conventions the vector field is $x_\rho\partial_\sigma-x_\sigma\partial_\rho$.

## 2. Local affine actions before identifying translation

In one parity let $\widehat{\mathcal Q}_w$ be $\mathcal Q_w$ of Flux, represented by the centered fields, with the identity adjoined in even parity. The parity determines whether the upper weight is an integer or a half integer. Write $O(v;g)$ in this paper for the field of $v$ in this enlarged space, with $O(1;g)=\int g$. All derivative coordinates up to $w$ are included in the definition. The spaces are nested. A relation with a number is tested also with the empty spectator, which identifies the number. For instance the local map $P_b$ of $\mathsf p_b$ exists by Flux section 2 with $u=4$ and has values in $\widehat{\mathcal Q}_{w+1}$. Denote the local derivative map by $D_b$, of the same weight bound. Thus on fields
$$
          O(P_b v;g)=\mathsf p_b O(v;g),\qquad
          O(D_b v;g)=-O(v;\partial_b g).
$$
Both maps kill the identity.

There is a map $\Sigma_A:\widehat{\mathcal Q}_w\to\widehat{\mathcal Q}_w$ linear in $A$, killing the identity and compatible with inclusion of smaller weights, such that
$$
   \mathsf M_A O(v;g)=
           \sum_\nu O(P_\nu v;(Ax)_\nu g)+O(\Sigma_A v;g).           \tag{3}
$$
The first term uses $P$, **not an assumed derivative law**. Here and below equalities of local expressions are tested with supports as in Flux (1).

We spell out the adaptation of Symmetry because it is needed before (1). Consider first covariance against an exterior word. Use the continuous partition at $z$ by $\chi_z$ of integral $a_q^4$, with vanishing first moments about $z$, and the surrounding cutoff $\phi_z$ in Flux section 2. Take $q$ interior. In (2) split $x=z+(x-z)$. The part with $Az$ integrates to the first term of (3) by affine reproduction and the known map $P$. The remaining shell is
$$
          Y_z=\Theta_{\mu\nu}
               \big(((Ay)_\nu\partial_\mu\phi(y))_z\big),
      \qquad y=(x-z)/a_q .
$$
Its scaled profile incurs no power of $a_q^{-1}$. Apply the thin estimates of [Local generation section 2](simple_generation.md) exactly as for Flux (2) with $s=0$. For $H=M_{0,q}$ and $\eta=1/100$ the shell costs $C H^\eta$, the inner field $C H^{w-4+\eta}$. Tune the inner field through $w-1$, with the usual zero-dimensional choice below the least nonconstant weight. The shell needs no tuning at weights below three. The exponents for the two inputs are $3-\eta,w-\eta$, and for the connected pair tuned through $w$ use $w+1-3\eta$. This is permitted by the sum of the input exponents. Unjoined terms use their product and centering. The integrated remainder is bounded by
$$
        C P_q^C H^{4+\eta+w-4+\eta-w-1+4\eta}
                                = O(H^{-9/10}).
$$
The shape Taylor expansion of $g$ needs only fixed seminorms on the original fields, so its remainder is negligible by taking a high enough degree. Use the one-label inverse bound in the tuning. The part subtracted from the **pair**, after convolution, gives fixed fields of total weight at most $w$ up to a vanishing error, by the estimate after (2) of Flux.

For the subtraction from the **inner** field one must keep the center $z$ until after the induction. Write this thin field as a sum of fixed-coordinate terms $O(d;\psi_z)$ of weights $u\le w-1$, allowing profile derivatives in $d$. For each such term the shell $Y_z$ acts by the lower-weight case of (3) for the rotation about $z$. Its output is
$$
         O(\Sigma_A d;\psi_z)+
             \sum_\nu O(P_\nu d;(A(x-z))_\nu\psi_z).                \tag{4}
$$
A field of fixed total weight $u$ in $d$ costs $C P_q^C H^{4-u+\eta}$ before the outer factors by the single-field estimate in Flux section 2. This includes any derivatives taken as labels. In the second term the field weight is at most $u+1$, and $(x-z)$ pays exactly the extra $H^{-1}$ on its shape. For example the integrated bounds for a further total of $j$ Taylor and convolution derivatives on $g$ in the first and second terms are respectively
$$
          C P_q^C H^{w-u-j+3\eta},\qquad
          C P_q^C H^{w-(u+1)-j+3\eta}.
$$
Thus terms exceeding the weight budget disappear in both cases. If the actual output weight is smaller, retain the same bound with the smaller weight. The terms below the budget are elements of $\mathcal Q_w$ regardless of the possible growth of their coefficients. This proves the induction estimate with the true $P$ on the right. It works unchanged for a derivative label, since differentiation of its test is included in its weight and $P$ commutes with that differentiation.

Take limits first at fixed $q$ for all needed shapes, with the same tunings for all centers by translation as in Flux. A finite separating list in $\mathcal Q_w$ gives convergence of the approximating classes by the integrated error bound, as in Symmetry (16). This proves (3) modulo scalars. The scalar of the difference on the right after the first term has been removed is a translation-invariant distribution in $g$ by translation of (2) and cancellation of the $Az$ part. It is therefore a multiple of $\int g$. This completes (3) on the enlarged spaces. The construction takes null fields to zero since the defining test can include the shell among its spectators. Linearity, equivariance under the given finite group and consistency in $w$ follow from uniqueness.


## 3. Rotation on the current multiplet

On $\mathfrak M$ we can already use $P_b=D_b$ by Trace section 3. On the two charged scalar bilinears $\Sigma_A=0$ by finite covariance, since no two-form is invariant under the proper signed permutations. On the single neutral vector $R$, the maps from a two-form and a vector to a vector are the ordinary one and its dual. This can also be seen by changing signs on pairs of axes. The nonzero coefficients have each of four indices occurring an even number of times, or all odd. Antisymmetry and the permutations leave one choice in each case. The normalization of $R$ cancels on the two sides of the local test and the coefficient is independent of scale. The free comparison in Trace section 2 with $A$ antisymmetric gives the ordinary vector action, with the dual coefficient zero. Indeed the same computation of the affine flux at scale $q$ uses the rotation of the free spinor by $\mathsf S_{\rho\sigma}=[\gamma_\rho,\gamma_\sigma]/4$ on its components, as in Algebra Lemma 3. No multiplicity of invariant color pairings enters. A scalar term on $R$ is forbidden by inversion.

The mixed action with supercharges can be calculated without restricting the interior word. By the difference-of-shell calculation in Flux section 4, $[\mathsf q,\mathsf M_A]$ is the flux of the transformed current of (2). Substitute the formula for $Q\Theta$ in Trace section 3. In the first term the second derivative on the cutoff is symmetric and its contraction with $\mathsf S_{\mu\lambda}$ vanishes. In the second term use $J_\mu(\partial_\mu(x_\rho\partial_\lambda f))=0$ since the differentiated test before $\partial_\mu$ is supported on the shell. The remaining terms in the $(\rho,\sigma)$ plane are
$$
    \tfrac12\mathsf S_{\mu\rho}J_\sigma(\partial_\mu f)
       -\tfrac12\mathsf S_{\sigma\lambda}J_\rho(\partial_\lambda f)
       +\tfrac12\mathsf S_{\sigma\rho}J_\mu(\partial_\mu f)
                                            -(\rho\leftrightarrow\sigma).
$$
They sum to $-\mathsf S_{\rho\sigma}\mathsf q$ with the component convention of Algebra (39a). Thus
$$
       [\mathsf M_{A_{\rho\sigma}},\mathsf q]
             =\mathsf S_{\rho\sigma}\mathsf q,\qquad
       [\mathsf M_{A_{\rho\sigma}},\bar{\mathsf q}]
             =\mathsf S_{\rho\sigma}\bar{\mathsf q} .                 \tag{5}
$$
On $\mathfrak M$ the formulas generating the spinors, currents, tops and tensor from the bilinears in Flux (9) and Trace are equivariant spin contractions. Since the orbital action there is the actual derivative, (5) carries the usual index action to those fields, including derivatives with their tensor indices. To see it on a derivative, take the derivative of the test in (3) and commute past $(Ax)_\nu$ using $P_\nu=D_\nu$ there. This adds the vector action on the derivative index. A scalar term in $\Sigma_A$ on the remaining fields is excluded by fermion parity, charge or the absence of a proper signed invariant pairing of an antisymmetric two-form with a scalar or a symmetric tensor. The scalar in a mixed supercurrent action is already a spin intertwiner. In particular the following are full distributional identities with all separated spectators:
$$
 \begin{split}
       \mathsf p_b\Theta_{\mu\nu}&=\partial_b\Theta_{\mu\nu},\\
       \mathsf M_A\Theta_{\mu\nu}
          &=(Ax)\cdot\partial\Theta_{\mu\nu}
             -A_{\mu\lambda}\Theta_{\lambda\nu}
             -A_{\nu\lambda}\Theta_{\mu\lambda}.                    \tag{6}
 \end{split}
$$
We distinguish the minus in the component formula for an indexed field from the action on its basis label. For example $\Sigma_A$ on the labels of a vector has matrix $A$, since the image of basis label $\mu$ has coefficients $-A_{\mu\lambda}=A_{\lambda\mu}$.

## 4. Two commuting actions on finite lists

We use ordinary commutators of the even operations. The ordered difference of two nested fluxes is obtained by applying the outer transformation to the current of the inner shell. Indeed subtract its action on the interior with a smaller cutoff from the action on the whole product with a larger one. The difference is supported between the two cutoffs, and the smaller cutoff surrounds precisely the interior. This proves the rule also in the presence of arbitrary exterior words. Apply it to (6). On **every** word it gives
$$
       [\mathsf p_b,\mathsf p_c]=0,\qquad
       [\mathsf M_A,\mathsf p_b]=\mathsf p_{A b},\qquad
       [\mathsf M_A,\mathsf M_B]=\mathsf M_{[A,B]} .                  \tag{7}
$$
For the first identity integrate the derivative onto the test and use conservation with $\partial_b f$. In the second the test differentiation from the orbital term combines with the action on the contracted current index $\mu$ to give the cutoff $(Ax)\cdot\partial f$ supported on the shell. This term vanishes. The other tensor index gives $A b$. For the third, replace $b$ by $Bx$. The differentiated coefficient adds $-BAx$, leaving $(AB-BA)x$. The shell with cutoff $(Ax)\cdot\partial f$ again vanishes since the weighted current is conserved. This argument fixes the order of the commutator without interchanging the roles of test functions and field labels.

Use (3) to compare coefficients in (7). For instance $\mathsf M_A\mathsf M_B O(v;g)$ contains terms with two $P$'s and the product of the two affine multipliers on $g$, two mixed terms and the constant term $\Sigma_A\Sigma_B$. The local actions take the test as supplied, including its multipliers. The two-$P$ terms commute, and the first-order terms are given by the second commutator of (7). Subtracting yields
$$
    [P_b,P_c]=0,\qquad
    [\Sigma_A,P_b]=P_{Ab},\qquad [\Sigma_A,\Sigma_B]=\Sigma_{[A,B]} .
                                                                    \tag{8}
$$
More explicitly the second identity is obtained first by canceling the two-$P$ terms in $[\mathsf M_A,\mathsf p_b]$. Thus no uniqueness of a polynomial representation of a distribution is needed.

For physical derivatives use $O(D_b v;g)=-O(v;\partial_b g)$ in (3). Since $[D_b,P_\nu]=0$ by translation covariance of a constant flux, the term in which the derivative hits $(Ax)_\nu$ gives
$$
             [\Sigma_A,D_b]=P_{Ab}.
$$
For example the first term of (3) applied with the differentiated **test** is $-O(P_\nu v;(Ax)_\nu\partial_b g)$. The one with differentiated **label** is $-O(P_\nu v;\partial_b((Ax)_\nu g))$. Their difference gives exactly the claimed term. Consequently
$$
         X_b=P_b-D_b:\widehat{\mathcal Q}_w\longrightarrow
                                    \widehat{\mathcal Q}_{w+1},
          \qquad \Sigma_A X_b=X_b\Sigma_A .                          \tag{9}
$$
The two occurrences of $\Sigma_A$ in (9) are in the respective weight lists. The difference is an intertwiner of the Lie algebra actions with no vector action on $b$. In contrast, the *given* finite symmetry $U_R$ on the physical labels has
$$
      U_R X_b U_R^{-1}= X_{R b}                                     \tag{10}
$$
by the tensor covariance of Flux and Trace and the ordinary change of a derivative. This identity includes the unit correction. For the central inversion it reads $-X_b$ on the right.


## 5. Comparing the two spin actions

We show that the same group element of $\operatorname{Spin}(4)$ implements the central inversion in (9) and (10). In fact the argument works on the entire proper signed spin group. It is essential to have an **exact Lie algebra action** before using its free limit.

Let $F$ be the finite spin double cover of the proper signed permutations, acting by $U_R$. We take the action on labels that sends a vector label $b$ to $R b$ and the spin lift compatible with the Clifford action in (5). Equivariance of (3) means
$$
                  U_R\Sigma_A U_R^{-1}=\Sigma_{RAR^{-1}} .           \tag{11}
$$
The two central lifts of inversion are available, and the lift used for a product of two half-turns is taken with those same signs. By (8), on each finite $\widehat{\mathcal Q}_w$ the matrices $\Sigma_A$ integrate to a representation $\Pi$ of the simply connected compact group $\operatorname{Spin}(4)$. This uses finite-dimensional Lie theory only. In particular it does not presuppose the action of a geometric rotation on an arbitrary Schwinger function. By (11),
$$
                   Z_R=\Pi(R)^{-1}U_R,\qquad R\in F
$$
commutes with all $\Pi(g)$, since it commutes with every infinitesimal generator. Hence $Z$ is a representation of the finite group $F$. It fixes the identity.

We next work modulo the identity. At an interior $q$ choose the free complement $B_w$ invariant under $\operatorname{Spin}(4)$ in the label space of [Short distances](simple_short_distance.md). One may take the orthogonal complement of the free equation space in a rotation-invariant norm on the finite jet list, including the derivative labels. The projection to the free quotient is then equivariant. For all large $q$ the map
$$
                 j_q:B_w\longrightarrow\mathcal Q_w,\qquad
                       v\longmapsto [I_q v]                           \tag{12}
$$
is an isomorphism. Here the square brackets mean the centered class. This follows from the uniform lower test (6) there and equality of null dimensions in [Equations (1)](simple_equations.md). By finite equivariance
$$
                  j_q^{-1}U_R j_q = U_R^0 ,
$$
the given free label action. The isomorphism is used in just this one list of weights. No estimate on its condition number as $q$ varies is needed.

We claim that on $B_w$
$$
            j_q^{-1}\Sigma_A j_q\longrightarrow\Sigma_A^0,           \tag{13}
$$
the usual infinitesimal rotations of the free quotient. For a detailed test of (13), put the small ball at the origin and take $g_q(x)=g(x/a_q)$ there. In (3) use the shell $\phi(x/a_q)$ surrounding $g_q$, together with any of the finitely many scaled exterior tests separating $B_w$. Resolve the **subtracted** orbital term again by the constant stress flux with this shell, now on $O(j_q v;(Ax)_\nu g_q)$. Its factor $a_q$ from the profile cancels the derivative $a_q^{-1}$ of the shell. The first term (2) already has no net power. Thus, tested in covariance, the left side after subtraction is the difference of the following two types of separated, scale-normalized products, in variables $y=x/a_q$:
* $\Theta$ on $(Ay)_\nu\partial_\mu\phi(y)$ and the input on $g$,
* $\Theta$ on $\partial_\mu\phi(y)$ and the input on $(Ay)_\nu g$.

The class of the centered $\Theta$ in these units tends to the free tensor translating both letters by Flux section 4. For weight four the multiplier in its definition of $\Phi_q$ is one. We can replace any null part of its representative in these separated products. Short distances (3) thus gives the corresponding free difference up to $o(1)\|v\|$, uniformly on these tests. The latter difference is precisely the rotation of the free label. For clarity, on free letters the affine current gives $x_\rho\partial_\sigma-x_\sigma\partial_\rho$ plus the spin generator on $X$ and the two vector generators on $F$. This is the free calculation of Algebra Lemma 3 in the same color metric as Flux (5). The contraction on a free invariant tensor simply sums this action on its letters. Derivative indices transform by the ordinary derivative commutator. The free normal ordering is rotation covariant, so the same identity holds on Wick polynomials including the lower weights. These are exactly the free quotient tests in (12). No formula for the action on an interacting multi-letter field has entered this comparison.

On the right in the subtracted (3) the tests are the same finite separating matrix applied to $j_q^{-1}\Sigma_A j_q v$. Its smallest singular value stays bounded below. Applying it also to $\Sigma_A^0 v$ gives the free answers up to $o(1)\|v\|$. Subtraction and the lower bound prove (13). Corrections involving the identity were removed by covariance. In particular, any possible numerical term in $P$ has not been set to zero.

For each fixed $R\in F$ express its spin lift as a fixed product of exponentials. By (13) the matrices of $\Pi(R)$ in (12) tend to $\Pi^0(R)=U_R^0$. This holds on the free quotient since its generators are the ordinary letter and derivative generators just identified, with the same spin lift. Hence
$$
                       j_q^{-1} Z_R j_q\longrightarrow 1 .
$$
On that quotient $Z_R$ has finite order, independent of $q$. Its eigenvalues do not change by conjugation, so they are all one. A finite-order complex matrix with that spectrum is the identity. On the enlarged space it acts identically on both the quotient and the identity line. Therefore $(Z_R-1)^2=0$ there too, and finite order again gives $Z_R=1$. We have proved
$$
                  \Pi(R)=U_R\quad(R\in F)                            \tag{14}
$$
including all identity terms. By the same comparison one can identify the isomorphism class of the full continuous representation modulo constants with that of the free quotient. Indeed (13) gives convergence of characters on every fixed group element. The characters on the interacting side are independent of $q$, so the characters are equal on the group. This assertion concerns equivalence of representations. It gives no canonical identification of renormalized fields with bare tensors.

## 6. The conclusion and the role of the test

Take $\iota=\exp(\pi A_{12})\exp(\pi A_{34})$ in the spin group, meaning the product of the two lifted paths. Its vector action is $-1$. By (9), $X_b$ intertwines the integrated representations at $w$ and $w+1$. Taking the matrices of $\iota$ and using (14) makes the left side of (10) equal to $X_b$ itself. But (10) gives $X_{-b}=-X_b$. Therefore $X_b=0$ on the enlarged spaces at every finite weight. This proves (1), including a possible scalar output. In particular $\mathsf p$ annihilates the expectation of any entire disjoint word by physical translation invariance.

The same-chirality relations and the mixed bracket now give the local supersymmetry algebra with actual translations on every field. The map $D_b$ commutes with the supercharges by Flux. Equation (3) becomes the ordinary orbital action plus the finite representation $\Sigma_A$. Thus (5),(7) and the graded relations are the super-Poincaré relations in the Euclidean spin conventions on separated insertions. This argument requires neither reconstruction nor a generation bound in the color algebra. It does not establish a rotation-invariant vacuum by algebra alone.

As another consequence [Sign section 2](simple_smooth.md) applies to each finite list of local fields. They have smooth separated functions satisfying (1) there with the full list of weights. Higher representation tensors and field equations enter the comparison only through the finite complement (12).

[Finite checks](check_simple_translations.py) treat the shell commutator, derivative identity, central lifts and their restriction on a mixed tensor representation, including the effect of a finite-order condition on a triangular identity extension.
