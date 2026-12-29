# Reflection with a magnetic class held fixed and temporal flux varied

## 1. An exact cut inequality

Fix a compact simply connected simple group $S$ and a finite subgroup $\Gamma\subset Z(S)$. Use the lifted plaquette action of [Products](products.md) (1)–(3) with a cap also satisfying [Center](center.md). The correction $b_p\in\Gamma$ is central, and the spinor is adjoint, with four antiperiodic axes. Use even side lengths. This note first treats the comparison integral of [Positive products](simple_positive.md) section 2, with any real mass parameter, heat time $u\ge0$ and real inverse Wilson coefficient $\beta_{\rm W}\ge0$. Its finite Grassmann functional is the oriented pairing with
$$
                 e^{\mu B}\bigwedge(e^{uH})\mathcal P               \tag{1}
$$
there. All assertions about (1) are **before division**.

Fix the reflection axis, used as time. A flux class $\beta=(m,e)$ consists of its three spatial plane products $m\in\Gamma^3$ and its three oriented time-space products $e\in\Gamma^3$. Take the same orientation of these last products for all the characters. The comparison current here is a cut form, with no assumption of supersymmetry of (1). Write $\widetilde I_{m,e}$ for the integral with the chosen two-cochain and $I_{m,e}$ for the actual adjoint half-overlap integral. Use center-relifting invariant fields, which include any gauge-invariant functions of the projected links, corrected local lifts, and adjoint exterior variables. Use strict positive-half insertions $F,G$, including linear combinations of fields with independent profiles and internal products. No reading needed for an insertion may cross either of the cutting planes. Stencils inside a contractible patch can use ordinary lifted links after local removal of the background. More generally take the **same** half insertions at fixed $m$ for each $e$, with the temporal corrections kept on a cut. The reflection in the following formulas is the antilinear reflection reversing the order of the word, using the same field-order convention as in Positive products.

There is a half-space map $F\mapsto v_F$ and a unitary action $D(e)$ of $\Gamma^3$ such that the matrix of comparison values is the limit of
$$
              \widetilde I_{m,e}((\mathcal R F)G)
                           =\langle v_F,D(e)v_G\rangle .             \tag{2}
$$
Precisely, the representation and vectors on the right can be taken at each finite layer approximation and then the matrix entries converge. Equivalently one can realize the limiting matrix by Gram representation on the finite Fourier components. Consequently
$$
 \begin{split}
      |\widetilde I_{m,e}((\mathcal R F)G)|^2
         &\le \widetilde I_{m,0}((\mathcal R F)F)
                                 \widetilde I_{m,0}((\mathcal R G)G),\\
       |\Gamma|^{-3}\sum_e \overline{\chi(e)}
                           \widetilde I_{m,e}((\mathcal R F)F)&\ge0,
                        \qquad\chi\in\widehat{\Gamma^3}.            \tag{3}
 \end{split}
$$
In particular $\widetilde I_{m,0}$ is positive on reflected squares. The result holds also for finite products of simple factors, using the image of $\Gamma$ in each and the graded product of the respective exterior integrals.

## 2. Construction of the matrix

Choose the representative of Products section 1 for each spatial flux, independent of time, using fixed spatial seam coordinates. For each $e_l$ put its time-space faces at the exit time crossing and the chosen spatial seam in direction $l$. This gives the prescribed periods, by using the inverse element if the orientation is reversed. It is closed. Relifting the links with a central one-cochain carries any representative with those periods into this one by a Haar-preserving change of variables. The adjoint links are unaffected, so $H$ and the fermion factors in (1) have no new twist in this description. In particular there is no assumption of constant transition matrices in $S$ solving a commutator problem. All possible $m,e$ are treated by this same placement.

As in the proof of Positive products, fix the two sets of crossing links to identity using independent changes of variables on the distinct negative boundary rows. Use at least two sites per half, as on the sequences considered here. The spatially corrected plaquettes are then interior factors matched on the two sides, because their corrections are identical there and the plaquette weight is real and conjugation invariant. The temporal faces use the Gram vector $k(u)$ of (2) of Positive products. For any $z\in\Gamma$
$$
            W(z u^{-1}v)=\langle k(u),D_0(z) k(v)\rangle ,
                  \qquad D_0(z) k(v)=k(zv).                         \tag{4}
$$
Here overall positive normalizations may be included in the vectors. The latter rule is unitary on their closed span by left invariance of the kernel. On oppositely oriented faces use $D_0(z^{-1})$, since $W$ is inversion invariant. On a product of lifted factors take the tensor product action. Thus the product of all cut faces uses a tensor product of these unitaries for the exit faces indicated by $e$, identity elsewhere. It is a representation because $\Gamma$ is abelian.

The fermion part is exactly the layer calculation of Positive products section 2. All phases in (4) act on the gauge Gram variables alone. The two matched crossing channels have the entry and exit signs of that proof because the antiperiodic time seam is unchanged. The fixed magnetic class changes neither the onsite factorization nor the real adjoint matrices on those links. At each layer order there is a sum of inner products of the integrated half vectors with the action (4) on the corresponding gauge component. A sum of such spaces uses a direct-sum unitary. This proves (2) at that order for each parity. Mixed parities have zero pairing by total fermion parity. Take the limit in the finite integrals as in Positive products. Cauchy–Schwarz and the orthogonal projections
$$
                  |\Gamma|^{-3}\sum_e\overline{\chi(e)}D(e)
$$
give (3). If desired, apply the limiting positive forms for each $\chi$ to construct the Hilbert spaces of the Fourier components and sum with their characters, giving (2) directly at the limit.

For words pulled back from a coarser observation level the same argument applies if all the determination neighborhoods and regulator draws used within each half are independent of the other half at fixed finer variables and the averaged halves are reflected copies. Integrate the unused draws first. The buffer and sharing conditions are those in Positive products after (4). Possible readings of spatial seams inside a half use the same $m$ in both copies. One may take arbitrary fixed real combinations of admissible insertion prescriptions and, by sesquilinearity of the form, arbitrary complex linear combinations with their conjugates on reflection.

## 3. Exactly what has to pass to the physical measure

For $\mu=u=0$ the comparison ket does not implement the physical occupied projection. Nor does a fixed nonzero $u$ by itself give the massless integral. We will use (3) by proving an estimate with the **untwisted** real compensators $u_0,\widetilde u_0$ of [Periodic comparison](simple_periodic.md) section 4, on a selected sequence. In the notation of that comparison the necessary statement for one supported pair of insertions is
$$
      e^{-u_0} I_{m,e}((\mathcal R F)G)
       -e^{-\widetilde u_0}\widetilde I_{m,e}((\mathcal R F)G)
                      \ \longrightarrow\ 0                         \tag{5}
$$
at fixed physical period, or a common retained-level version with the second error of Positive products (4) subsequently taken to zero. Each compensator must be independent of $m,e$ in (5). The required estimate is established under the multiscale hypotheses in [Comparison in flux](flux_transfer.md). In particular it is unnecessary to make a choice of sign for the pointwise integrand of the auxiliary real mass in (1).

Let the untwisted compensated massless partition function have a positive limit at this period. Then by dividing (3) by this same quantity and using (5), any limiting physical forms normalized by the untwisted partition function obey [Vacuum multipliers](vacuum_multipliers.md) (1) and (7). With the identity insertions and successive axes one obtains
$$
        0\le\lim \frac{I_\beta(1)}{I_0(1)}\le1 .                    \tag{6}
$$
For the first inequality use physical nonnegativity from the paired orientation, and for the second remove the incident entries of any one axis at a time using (3). No implied inequality for $I_\beta$ at a finite cutoff was needed. Ratios of nonempty words here and in (5) always use the untwisted vacuum. In particular the form can be defined when $I_\beta(1)$ vanishes identically by [Center (2)](center.md).

[The cut checks](check_flux_reflection.py) include all temporal characters, the flux-removal order and a strictly nonzero numerator with zero vacuum component in a finite multiplier model.
