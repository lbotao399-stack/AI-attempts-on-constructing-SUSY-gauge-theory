# Simultaneous mass removal in the weighted BV comparison

Use [the two vertices and weights](higgs_soft.md) at the same $s\ge1$, $R=sM$ and keep both site profiles and the actual AP seams. Write $S_R,S_H$ for the linear and quadratic source exponents of [Moving-frame BV](higgs_reduction_bv.md) prior to multiplying by the action densities. In particular the gauge groups are $G,H$ respectively, and the principal spinors occur in the source table in both theories. $\Delta$ acts on densities with the reference Jacobians specified there. The odd gauge ghosts and the commuting SUSY ghosts are formal variables.

## 1. What to compare

Write $C_H$ for the **source Hamiltonian** of the ordinary gauge transformation $s_g$ on the residual coordinates, including $s_g c_H=c_H^2$. It is unrelated to the numerical constant $C_{G,H}$ in the frame integral. Define
$$
 \begin{split}
   E_R &= e^{-C_H}\mathcal P_R(\rho_{R,t}e^{S_R}),&
   E_H &= A(h)\rho_{H,t}e^{S_H-C_H},\\
   \partial_H &=e^{-C_H}\Delta_H e^{C_H}
                        =\Delta_H+(C_H,\,\cdot\,).
 \end{split}                                                       \tag{1}
$$
Use the moving-frame cutoffs on the left. The full exponential is recovered exactly by multiplying back. Factoring out the common gauge law avoids assigning a bounded size to $c_Hu$ when $u$ grows like $s$. The differential in (1) squares to zero since $\Delta_H$ does, and the displayed formula follows from [BV (2)–(3)](bv.md). It includes differentiation of **all** field-dependent coefficients, also $A$ in the original-vertex row. In the first row of [Soft (1)](higgs_soft.md) one has $A=1$.

**Theorem.** In each fixed formal coefficient the following estimates hold, with the polynomial weights of [Soft (3)](higgs_soft.md):
$$
 \begin{split}
  t^m\|E_R-E_H\|_j &\le C_j/M,\\
  \partial_H E_R
       &= e^{-C_H}\mathcal P_R\Delta_G(\rho_{R,t}e^{S_R}),\\
  t^m\big|\langle \partial_H(E_R-E_H),p\rangle\big|
       &\le C_j/M .
 \end{split}                                                       \tag{2}
$$
In the last line integrate the physical light coordinates, with fixed coefficient extraction in all other variables. Each component of $p$ and its first residual bosonic derivatives in unit local coordinates must be bounded by the specified polynomial weight with constant one. Allow a fixed finite list of exterior and source components. Link frames and derivatives may be taken in finitely many smooth charts on the compact group. The test can depend on $s,M$. This is a distribution estimate in the Ward row. If $\mathfrak h$ acts trivially on $W'$ the last line holds also in the **integrated absolute coefficient norm** of the first line and the common gauge exponential can be kept in all three lines, with $\Delta_H$ in place of $\partial_H$. This includes every principal orbit.

## 2. Proof

The exact middle identity is [Moving-frame BV sections 2–3](higgs_reduction_bv.md#2-coordinates-for-the-gauge-ghosts) after conjugation by $e^{C_H}$. In particular use the broken ghost shift $\omega$, set the orbit coordinate and its odd variation to zero as there, and retain
$$
                      s c_H=c_H^2+\operatorname{pr}_{\mathfrak h}\omega^2 .
                                                                    \tag{3}
$$
Using $D$ instead of $c$ in [Soft (6)](higgs_soft.md) is a change of the heavy integration variable after putting the heavy physical antifields to zero. The canonical light components are those on $\Phi=Rw+u+i c$ with $c$ the real imaginary-tangent displacement. In particular no term from the derivative of the heavy change of variable is lost. It can equivalently be made inside the density integral with the exact site Jacobian of Soft (7).

The common gauge transformation on all light variables is exact since the coordinate maps are $H$-equivariant. It has no heavy dependence. After removing this transformation from the exponent, **no residual $c_H$** occurs. The only $c_H^*$ dependence is (3) with its gauge term removed. We next give size estimates on each projected source.

Use the positive function in [Soft (9)](higgs_soft.md), denoted by $P$ here. All bounds below allow fixed polynomial losses in $1+P$ and are for entries in the two divided odd coordinate systems of Soft section 3. A central scalar difference is a combination of two oriented bond differences, with the $Rw$ pieces cancelled. Each has leading term $LX+h u_y-u_x$ (or the reverse with its frame), with $O(1/M)$ error by Soft (8). A $Q_z$ scalar variation is linear in the principal spinors, which have bounded rows after the divisions. Thus $\omega=O(1/R)$ by the inverse of $J$ in Soft (6). Its contribution to $s u$ on $Rw$ is exactly zero by projection to $W'$. On the remaining pieces it costs $C(|u|+|c|)/R=O(1/M)$ with the allowed losses. Similarly $LX$ is killed in the projected central difference. These are the only potentially growing scalar terms in $s u$ and $Q\psi$ once the gauge law has been removed. In $Q\lambda$ the residual moment is exactly $\mu_H(u)$ by Soft (6), already bounded in the chosen units.

For the projected link, fermion transport, clover, independent algebraic spinors, rigid ghosts and the quadratic tensor use [Moving-frame BV section 4](higgs_reduction_bv.md#4-limit-of-the-source-table). Their changes use $\omega$, the smooth link displacement $O(|X|/R)$ and the change of a principal spinor row in the divided coordinates. The last difference is $O(1/M)$ on the comparison region of Soft section 4 and bounded in the tails. The clover projects to the one for the restricted faithful module and restricted metric. In particular there is no new normalization for the SUSY or translation ghost. The remaining coefficient of $c_H^*$ is $O(R^{-2})$ throughout the tube by (3). No derivative of $B$ has been dropped in making the **density** comparison. Such derivatives in the Ward equations will be generated by applying the density differential to the compared integrals.

For each formal coefficient the exponential is a finite polynomial computation. Apply the domination and tail proof of Soft (9)–(10), including the same tree integration. This proves the first line in (2). We also have the stronger bound
$$
                  t^m\|\partial_{c_H^*} E_R\|_j\le C_j/R^2,
                   \qquad \partial_{c_H^*}E_H=0.                  \tag{4}
$$
In particular the use of the exact correction in (3) is compatible with the simultaneous estimate.

To prove the last line of (2), apply $\Delta_H$ by integration by parts on the physical base variables. Each term has at most one such derivative. Derivatives with respect to exterior or formal variables just select finitely many coefficients. The gauge bracket in (1) has an extra feature. On $c_H$-independent inputs all its terms proportional to $c_H$ together give the infinitesimal residual gauge action on the entire tensor, including the colift on antifields and the coadjoint action on $c_H^*$. They vanish by equivariance and invariance of the reference volumes. The term with no $c_H$ comes from differentiating $C_H$ in $c_H$ and the input in $c_H^*$. The corresponding gauge generator paired with physical antifields is $O(1+|u|)$ with bounded spinor coefficients. This is at most $C s$ times the allowed polynomial losses. By (4) its cost is $O(s/R^2)$, within $O(1/M)$. Equivariance alone would not have estimated this last term. The use of integration by parts is justified at each fixed parameter by the soft Gaussian and the tube cutoffs. It yields the claimed uniform bound even if a pointwise derivative of a charged hopping term costs $s$.

## 3. Strong version and scope

If $\mathfrak h W'=0$, no derivative of a residual hopping in a continuous $H$ direction sees $u$ because the components act on $W'$ by locally constant matrices. In (8) of Soft, $\mathfrak h c_0(u)=0$ too. The remaining tangent derivative on $c-c_0(u)$ costs $O(|D|/R)$. A derivative in $u$ sees $d c_0=O(|u|/R)$ and a derivative of $(J^*)^{-1}D$ of order $|D|/R^2$. These estimates give the same first derivative comparison of the kinetic and source entries, with the old polynomial losses. The $u$ derivative of the pin correction costs $2|c|\|d c\|/s^2$. The spectral projection on the inner comparison region has first $u$ derivative $O(1/R)$ by its contour. Off that region the derivative of $f(\mathscr M^\dagger\mathscr M/(sR))$ stays bounded by $C/s$ in the tube since $\|\mathscr M\|\le C R$ there. Smooth link weights with any one extra derivative are bounded at fixed lattice, and derivative differences use another bounded derivative on the extended coefficients. Cutoffs may be taken as smooth functions of relative distances, with bounded derivatives supported in the rapid tails. The residual singular division in (10) of Soft is identically one here. Consequently the proof of the first line of (2) also compares one physical derivative in the same integral norm. This proves the strong assertion since the common gauge Hamiltonian and its derivatives have no growing $u$ coefficient.

At each finite parameter $\partial_H^2 E_R=\partial_H^2 E_H=0$. Both assertions use the full weighted sources, including arbitrary profiles before restriction to the single global commuting spin ghost and the odd translation vector. They apply to finite-lattice breaking as well as to a vanishing defect if further hypotheses imply one. For charged light matter (2) alone does not justify multiplying the Ward error by an unbounded unscaled composite, differentiating it arbitrarily in measured norm, or removing $A$ from the unmodified action. The estimates give no exchange with an interacting ultraviolet limit.
