# A strict source BV equation on the weak compact sequences

This is an application of [the actual off-shell lift](off_shell.md) to the full Wick source hierarchy of [Coincident products](wick_products.md). It gives global commuting SUSY ghosts **without** a square-zero constraint on their spinor. The physical spinor square still has a contact after the white fields are integrated. Keeping the two descriptions distinct is essential.

We use all models, rates and regular selections of [Higgs fields](higgs_fields.md), including $q=0$. This is a source equation at zero limiting scattering coupling. For the conditional interacting $SU(2)$ physical reconstruction the hypotheses and contact maps are those of [Physical](physical.md). The finite integral at nonzero coupling has the defect in [Off shell (4)](off_shell.md#2-exact-transfer-of-the-whole-weighted-equation).

## 1. The limiting white columns and the square

Let $\beta=(B,F_+,F_-)$ denote the added auxiliaries **in physical units**, $\beta=b_{\rm lat}/a^2$. Then the original independent centered Gaussians have covariance $G_b a^{-4}\delta_{xy}$, converging to $G_b\delta(x-y)$. All their mixed covariances with the physical fields vanish. Write $T=T_\zeta$ in this note for the physically normalized version of (1) of Off shell:
$$
           (T\beta)_\chi=h B,\qquad
           P_\sigma(T\beta)_\xi=i b_\sigma\zeta_\sigma F_\sigma,\qquad
           T G_b T^T=\operatorname{diag}(hh^T,-2B_\zeta) .
$$
Use $\Psi=(\chi,\xi)$, $K=C(\slashed\partial+\mathcal M_{\rm ch}(q))$, $E=K\Psi$ in the column order of [Higgs Ward (5)–(6)](higgs_ward.md#2-the-action-derivative-including-the-actual-yukawa-and-auxiliary-terms). Define
$$
     \mathcal Q\Psi=Q\Psi+T\beta,\qquad
     \mathcal Q\beta=G_b T^T E,\qquad
        \mathcal Q(F,X,D,q)=Q(F,X,D,q).                               \tag{1}
$$
The unmodified $Q$ is (2) of [Charges](higgs_charges.md#1-linearized-bv-with-the-background-retained) on the physical combinations. In particular the last entry is zero.

**Claim.** On all these labels with $v=\zeta^T C\gamma\zeta$ one has
$$
                    \mathcal Q^2=-v^\mu\partial_\mu                  \tag{2}
$$
as a rigid identity **before** deleting any equation-of-motion term. Derivatives act by prolongation on jets, with $\partial q=0$. To see this use (1) of this note and (3) of Charges on the original fields. On the added ones $T^T K Q\Psi=0$ follows by the projected invariance proof of [Off shell section 4](off_shell.md#4-strict-classical-closure-for-the-interacting-continuum-fields). In momentum matrices it is $T^T K V=T^T U^T K_b=0$, with $Q\Phi=U\Psi$, $Q\Psi=V\Phi$ on a potential presentation and $K_b$ the real bosonic Hessian. This uses the transpose momentum in the Ward equation and $U T=0$. Finally $G_b T^T K T=-v\cdot\partial$ by the same spin calculation with the canonical normalization. This proves (2). Alternatively specialize (6) of Off shell to the fluctuation scaling of Charges and restrict to the linearized gauge-invariant combinations.

The mixed Ward covariance has a simple check. In the Gaussian contractions,
$$
        \langle(\mathcal Q\Psi)\beta^T\rangle
                 =T G_b\,\delta,\qquad
        \langle\Psi(\mathcal Q\beta)^T\rangle
                 =T G_b\,\delta .                                     \tag{3}
$$
Indeed $\langle E\Psi^T\rangle=-1\,\delta$ while $\langle\Psi E^T\rangle=+1\,\delta$ with the opposite order. These terms cancel with the odd Leibniz sign. The other pairs follow from [Charges (6)](higgs_charges.md#2-a-local-current-including-the-massive-term) on the old fields and independence of $\beta$. The same two terms cancel for a local spin profile since it multiplies a delta. The localized extra exponent variations cancel pointwise as in Off shell, so the current in (7) of Charges is unchanged. For a local **translation** of the white fields use $T^\nu\partial_\nu\beta$. Its additional continuum exponent variation is $\frac12\int(\partial_\nu T^\nu)\beta^T G_b^{-1}\beta$. With Wick order in this term the two-leg translation identity holds by differentiating the white delta. For example on $\beta(x),\beta(y)$ the two varied kernels add to $-(\partial\cdot T)(x)G_b\delta(x-y)$, opposite the current contraction.

Products with these variables use [Products](wick_products.md) including the periodic zero of the **white** covariance. There is no omission on this block. Its Fourier multiplier is constant, it has edge weight four and (1)–(2) there hold including every fixed derivative, by finite differences of a delta. Use ordinary independent Gaussian variables and their full white internal pairing for the Wick operations at the finite lattice points. The one-edge proof retains this contact as a distribution. The other inputs and subtractions are unchanged. Thus the proof in [Current contacts](wick_ward.md) applies with these additional slots. The regularity statement used there away from an incident edge is immediate for a white covariance.

## 2. Why these are limits of the compact field variations

In the notation of [Higgs Ward](higgs_ward.md), $T_{\rm lat}=\sqrt{2/a}\,T$ and
$$
       E_{\rm lat,raw}
             =a^{5/2} E^\mathrm{lat}/\sqrt2
$$
at the first-limit flat background. Indeed a kinetic derivative is $C D_{\rm ov}\sqrt2 a^{3/2}\Psi$ and the mass term is $C (a/2)\mathcal M_{\rm ch} R_\alpha\sqrt2 a^{3/2}(\Psi+X')$. It follows from the finite (2) of Off shell that the additional variations in physical units are exactly $T\beta$ and $G_b T^T E^\mathrm{lat}$ after this first limit. The extra boson remains independent. The gauge-covariant translation of $\beta$ becomes the central difference with the external vector profile. For arbitrary fixed lists one can keep the full direct overlap before applying any further variation, differentiating the links in it when the mark requires this. The same support argument as in Higgs Ward suppresses every such isolated link derivative at the fixed-box step. Differentiation of the scalar coefficient of a mass row leaves $\delta q=g U$ and also drops out. Induction gives a finite sum of linear stencils at the first limit, including compositions with the free polar multiplier and the spin auxiliaries.

Together with their mutual covariances these stencils converge on elementary joint smears. In particular there is no need for a pointwise limit of $E^\mathrm{lat}$ as a random function. The free polar multipliers obey the derivative bounds in Products section 2, and each fixed composition increases the assigned derivative count by its order. The mass vertices use the common $q$. Terms ending on independent spin auxiliaries have continuum two-point limit zero by [Fields (6)](higgs_fields.md#3-derivation-from-the-finite-gaussian-on-the-regular-cone), also with fixed derivatives on tests. The corresponding white terms in (1) are bosonic and survive. The same statements apply to products with the assigned jet extensions by the vanishing-edge result of Products section 4. For a localized variation of a stencil, differences can also hit the profile. On elementary smears this gives its ordinary differentiated continuum expression. For a Wick label use the jet-by-jet hit prescription of Current contacts. We use rigid variations in the source equation below.

At fixed $N$ the finite arrays can include all these slots and the coefficient marks of the added normalized Gaussian powers, with finite degree bounds increasing with $N$. Integration at that stage costs only fixed Gaussian moments in addition to the bounds of [Stability](sqcd_stability.md). Thus the construction is obtainable on the same diagonal, with the same original denominator. The auxiliary-antifield shift in Off shell (8) supplies an independent way of evaluating all such equation insertions.

## 3. Global ghost equation for the full formal source

Work on the graded vector space of local Wick labels, including the white variables and the unit. Allow polynomials in $q,\bar q$, real components of the physical variables, spin slots, and all formal derivatives with the graded order. For precision use the subalgebra generated by the slots in the ordinary jet presentation of $A,u,\Psi,\beta$ in Charges section 1, with $q$ constant and $\mu(q)=0$. Thus $dF=0$, $dX=t_F q$ and $\partial_\mu D=d\mu_q X_\mu$ are imposed as kinematic identities. These are identities of linear distributions on the chosen background. Use consistent engineering dimensions for a sum that represents a relation, so that multiplying a zero edge by a spectator does not change the extension. Keep equation-of-motion jets as independent labels. Do not set the white fields to zero. The kinematic identities are needed in the strict square even before any dynamical equations are used. Use test functions as independent source coordinates for the jets, without identifying insertion of a derivative on an individual jet with external test differentiation through a collision.

Let $r_\alpha$ act on an ordered list by the odd graded sum of the $\zeta^\alpha$ coefficients of (1), including their action on all slots of a Wick vertex. The result at a vertex is Wick ordered with the new slot. Let $r_\nu$ be the sum over ordinary jet derivatives. Use the engineering degrees of $q,\beta$ equal to one and two respectively. Each $r_\alpha$ increases total dimension by $1/2$ and $r_\nu$ by one on nonzero terms. Constant coefficients and zero derivatives are kept with their assigned grade. On labels and on lists,
$$
             (\zeta^\alpha r_\alpha)^2=-v^\nu r_\nu,\qquad
                 [r_\nu,r_\alpha]=[r_\nu,r_\mu]=0 .                   \tag{4}
$$
Indeed all operations on derivatives in this equation are formal prolongations. The cross terms on two slots cancel by odd parity and (2) holds on each remaining slot. The generated list operations preserve the unshuffle coproduct because they act on one vertex at a time. We do not need to quotient out any null microscopic equation.

Define $\mathcal Z$ to be the formal generating function with Taylor coefficients the normalized joint product distributions, after the appropriate average over $q$, and with $\mathcal Z(0)=1$. Formal source variables have the parity of their labels. By the fixed edge argument of Current contacts section 1 and (3),
$$
                      \mathcal Z\circ r_\alpha=0,\qquad
                      \mathcal Z\circ r_\nu=0.                        \tag{5}
$$
This uses the full contacts at mixed white and spin legs. Restriction to invariant transported tensors is possible since all these operations intertwine the color action. For simultaneous translation of a whole list, the sum over internal edge ends cancels by translation invariance of each kernel. This agrees with translation of the entire joint test. No such claim about shifting an individual Wick label through the others is required.

Use the contragredient operations $L_X F=-(-1)^{|X||F|} F\circ r_X$ on the dual formal functions, as in [Physical section 1](physical.md#1-source-master-action-from-the-actual-contact-coefficients). Include independent commuting coordinates $\zeta^\alpha$ and anticommuting $\tau^\nu$, with
$$
             d=\zeta^\alpha L_\alpha+\tau^\nu L_\nu+
                              v^\nu\partial^L_{\tau^\nu}.
$$
Then $d^2=0$ by (4), since the $-v^\nu L_\nu$ from the first square cancels the term from differentiating $\tau^\nu$. Equation (5) gives $d\log\mathcal Z=0$. For sources and ghosts collectively denoted by $j^i$ with dual antifields, set
$$
       S_{\rm src}=\log\mathcal Z+\sum_i(-1)^{p_i} j_i^*\,d j^i .
$$
In the coefficientwise source sense we have
$$
                \boxed{\quad (S_{\rm src},S_{\rm src})=0,\qquad
                      \Delta_{\rm src}\exp(S_{\rm src})=0 .\quad}      \tag{6}
$$
The second identity merits specifying the divergence. On the shifted cotangent source variables it suffices to contract a source with the coefficient of **its own** antifield, using the convention of [BV (1)](bv.md#1-conventions-density-and-gauge-sector). That coefficient for each label has no dependence on its own source, since the primal action strictly raises engineering degree. The ghost block has the same property, since $d\tau=v$ and $d\zeta=0$. Thus every diagonal entry is identically zero **before** evaluating any spatial trace. No trace of a continuum delta at coincident arguments is defined or needed. The other terms are the bracket with $\log\mathcal Z$ and the square of the source field, both zero by (4)–(5) and BV (2). This proves (6). One can equivalently perform the divergence calculation with finite label-degree and test-coordinate projections, where each diagonal remains zero. These projections need not themselves preserve the Ward expectation at the last retained degree. The expectation identity is proved on the full formal tower.

All statements concern formal Taylor coefficients. Products of numerical distributions in the formal exponential have disjoint external variables, and a bracket with the linear source vector field just evaluates the corresponding operations on a finite list. Each list has finitely many possible slot hits, and the derivatives on the independent profiles are paired with smooth tests. Thus (6) is a specified source quantum equation. It is not a claim about a regulated value of an arbitrary infinite-dimensional BV Laplacian, a nonzero-coupling interacting continuum SQCD measure or the original finite-spacing defect.


## 4. Positivity through collisions on one side of the reflection

The extended coefficients of Products can also be used on the whole positive-time test algebra, allowing internal collisions on the positive side. The resulting positive space is still [Charges (11)](higgs_charges.md#4-all-four-charges-and-the-vacuum-multiplicity). There are no new propagating auxiliary particles.

Here are details. Take compact positive-time supports bounded away from the reflection plane. Use the signed-axis and root symmetric choice in Products. The reflection reverses the odd order as in Charges. On the added columns use $\Theta B(x)=B(\vartheta x)$, $\Theta F_\sigma(x)=F_{-\sigma}(\vartheta x)$ on their real contour. Their cross-reflection elementary kernels are zero by disjoint supports. All internal pairings and subtractions reflect to those on the other side because the tensors conjugate as in Charges, the cutoff is radial and the continuum Taylor operation commutes with reflection. No new counterterm can join the two time halves by (8) of Products.

At fixed $q$, expand an ordered positive-time word into partial internal pairings. For each choice of internally paired legs use the numerical $R$ on their graph and form the symmetric and exterior tensor of the remaining one-particle wave functions at the unpaired slots, with the usual contraction signs. Use zero for any unpaired white slot. This defines a vector: each elementary one-particle wave function as a function of its positive-time position is smooth in one-particle norm on the support. All derivatives have finite norms by the exponential Laplace factor away from the reflection plane. Uniform polynomial bounds in $q$ for the finitely many derivatives needed follow directly from the positive reflected kernels at separated times and the estimates of Fields section 4, including at zero mass. In particular one does not estimate a bare potential by $1/m^2$ as $m\to0$. Apply the finite-order distribution to the joint test times this Hilbert-valued tensor. The same estimate holds in Hilbert norm by testing against unit vectors. This also follows by smooth approximation with finite sums of fixed vectors times smooth scalar tests. There are finitely many terms at each length.

The cross inner product of the two expansions is exactly the extended reflected pairing: the remaining lines are summed over cross-pairings by the determinant and permanent rules, and the two internal $R$ factors multiply the smooth cross kernels by (8) of Products. This proves positivity, and the vectors embed in the same direct integral before invariance. The separated elementary words and the $q$ polynomials were already dense after invariant projection by Charges section 4. Finally a word containing white fields can have a nonzero lower-degree component from an internal delta, although a standalone white field creates the zero vector. This distinction is one reason to retain its contact in (3).

For the global action of (1), paired internal hits in the same graph cancel by (3) and the other invariances, leaving the one-particle variations on open slots. An unpaired white field varies into an equation row, whose one-particle norm is zero by (5) of Charges. An added white term in a variation of a propagating spin slot gives no one-particle vector. Hence the action on reflected states agrees with the four closed charges already constructed, with the same smooth domain. The strict algebra (2) and the physical equation contacts describe the same nonpropagating directions at different stages.

## 5. Finite checks

[The check program](check_off_shell.py) tests the full off-shell matrix square for both chiralities, the mixed white contacts with both orders, and the vanishing quadratic contact between the new auxiliary column and the old bosonic variation on $U(1),SU(2),SU(3)$ backgrounds. In the finite exterior algebra it compares all sixteen inserted subsets of a four-spin block on skew kernels of ranks zero, two and four, with a separate odd spin partner and three auxiliary antifields, in (8) of Off shell. The Gaussian mean shift is checked by rational polynomial moments for real and conjugate complex variables. These are tests of the formulas and signs. Products, state positivity and the coefficientwise source equation use the accompanying arguments.
