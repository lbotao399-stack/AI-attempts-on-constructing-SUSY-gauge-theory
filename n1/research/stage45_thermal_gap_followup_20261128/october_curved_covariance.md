# Curved coarse backgrounds for the bare October conditional covariance

This extends [the identity-coarse proof](october_identity_covariance.md) to the same bare Wilson–Majorana body on the retained-link domain
\[
 \delta=\max_p d(V_p,I)\le \min(\delta_0,g)
\]
for sufficiently small fixed \(\delta_0>0\) and \(g>0\). The constants are independent of the volume, the retained holonomies, \(g\), and the bare sea mass in the compact pin interval specified there. The original October kernel, its branch hypotheses, and every fallback tag are kept. We prove uniform simultaneous moments of the staircase-centered \(u/g\) and exponential pair covariance under the actual normalized bare conditional law at each such \(V\).

## Staircase coordinates and local flattening

Set the fine intra-cell forest to identity by transformations that are identity at the retained roots. Write \(E(V)\) for the staircase with every internal link identity and every crossing link from cell \(b\) to \(b+\hat\mu\) equal to \(V_{b\mu}\). Its fine plaquettes are identities or copies of coarse plaquettes, up to orientation and base-point change. In particular \(\max_p d(E(V)_p,I)\le\delta\). Write \(U_l=E(V)_l\exp(iu_l\cdot\sigma/2)\), \(|u_l|\le2\pi\), for all nonforest links. Left Haar invariance gives a product reference with the same principal-coordinate density as at identity. Forest orbit factors are unchanged.

Every fixed-radius fine support used below is contained in a bounded box of coarse cells on the cover. In such a box, use ordered coarse root paths from one chosen corner to gauge its coarse edges. A based edge loop is filled by a bounded number of coarse plaquettes by the ordered word sorting argument of the identity proof. Thus every transformed coarse edge in the box differs from identity by at most \(C\delta\). Extend that gauge frame constantly through each fine cell. It leaves internal staircase links at identity and sends all crossing staircase links in the box within \(C\delta\) of identity. The constants use box sizes only. This construction is local on the cover. A periodic link can occur several times in the box, with different unitary endpoint frames. Each such occurrence has the same tangent norm and at most a fixed number of copies. All estimates below sum occurrences before forgetting their labels.

Choose \(\delta_0\) small enough that every physical patch at the reference \(E(V)\) lies in the minimizing and best branches after this local flattening. The analytic uniform neighborhood of those branches is the one constructed at identity in the first note. A smaller common neighborhood applies here by the fixed support sizes and the preceding \(C\delta\) bound. The reference \(b_e(0)\) in the bond-tag sum is therefore independent of the endpoint site tags. Its penalty cost is \(O(\delta^2)\), since the thin transport is \(V_e\) at the staircase and the predictor differs from it by the estimate (3) of the first note.

## Quadratic subset bounds for the exact relative action

Keep \(A\) a set of variable coarse cells and write \(u_A\) for a configuration with \(u_l=0\) in the other cells. The coarse boxes used in the word fillings for a variable link and its crossing transport are bounded enlargements of its cell. In forest gauge a variable internal link is its root–link–root transport. A crossing link has distance at most \(C\sqrt{\sum_{\rm local}d(U_p,I)^2}\) to the thin transport \(T_e(U)\), and its staircase value is \(V_e\). The tagwise estimate for \(Q_e\) in the first note then gives
\[
 \sum_{l\in A}|u_l|^2\le C\left[
 \sum_{p\in\mathcal P_A}\operatorname{price}(U_p)
 +\kappa\sum_{e\in\mathcal E_A}\operatorname{price}(V_eQ_e^{-1})
 \right]. \tag{1}
\]
Here \(\mathcal P_A\) can be chosen to contain every plaquette used in those fills and every plaquette incident to a variable link. The set \(\mathcal E_A\) can be chosen to contain the relevant crossing coarse edges and every bond factor whose physical support \(A_e\) meets \(A\). Both sets have cardinality at most \(C|A|\); for each cell in \(A\), add all supports in a fixed-radius box around it. Every comparison has bounded incidence. The inequality uses \(|u_l|/\pi\le d(U_l,E_l)\). It holds for every complete tag assignment and includes any needed fixed-reference plaquette or bond in the two sets rather than deleting it.

The factors outside these two sets are exactly their baseline values. In particular the bond factors outside \(\mathcal E_A\) are tag neutral, because the physical supports of both endpoint site branches and the connector are unchanged there. They cancel from the relative integral. Write \(K_O(U,V)/K_O(E(V),V)\) before taking any logarithm and factor out those baseline terms. Every tag energy on the remaining sets is bounded below by \(c\sum_{l\in A}|u_l|^2\) by (1). Removing the baseline energy on these sets costs at most \(C\delta^2|A|\) before multiplication by \(\beta\). Averaging the remaining exponential over its exact tag probabilities preserves this lower energy bound. For the reverse estimate on the relative energy, each affected face satisfies
\[
 d(U_p,I)\le d(E(V)_p,I)+\sum_{l\in p}d(U_l,E(V)_l).
\]
Similarly the tagwise predictor bound and the last-link identity for \(T_e\) give
\[
 \operatorname{price}(V_eQ_e^{-1})
 \le C\left(\delta^2+\sum_{x\in A_e}\|u_x\|^2\right). \tag{2}
\]
The sets of factors have finite incidence. The upper energy bound follows by the same tag average. Thus the exact relative logarithm of the gauge action and \(K_O\) is between
\[
 c\beta\sum_{l\in A}|u_l|^2-C\beta\delta^2|A|
 \quad\hbox{and}\quad
 C\beta\left(\sum_{l\in A}|u_l|^2+\delta^2|A|\right). \tag{3}
\]

The two-region estimate of the identity proof also transfers. In (5) of that proof divide every \(b_e\) by its positive tag-neutral reference value \(b_e(0)\). The absolute log of each ratio is bounded by \(C\beta(\delta^2+\sum_{x\in A_e}\|u_x\|^2)\) by (2). Delete precisely the crossing factors in the three evaluations. Any site tag shared by different remaining regions has a patch unmodified from \(E(V)\); its minimizing frame is independent of the tag, including in any adjacent rough bond predictor. The reduced product therefore factors exactly. Restoring the deleted factors pays only their displayed bounds, once for each of the three evaluations. The result, in \(\psi=u/g\) variables, is a finite-range two-region bound with summands \(C(1+\|\psi_x\|^2+\|\psi_y\|^2)\) for adjoining regions, since \(\beta\delta^2\le4\). None of these arguments differentiates rough branch weights.

The lifted Pfaffian atoms and mixed Hessian bounds in the first proof apply at every real staircase center. Its first derivative need not vanish here. Its absolute single-link derivative is bounded by a uniform constant \(C_f\), by summing the same Cauchy estimates in (8) of that proof. Consequently for an \(A\)-supported perturbation its scaled cost is bounded by \(C_f g\sum_{l\in A}|\psi_l|\). Young's inequality leaves any fixed desired fraction of the lower quadratic constant in (3), with an additive \(C g^2|A|\). Its mixed, two-region bound follows from the same exponentially summable Hessian and is unaffected by linear terms. In particular the full scalar relative action is superstable with an allowed additive constant per cell, has a quadratic upper bound plus another such constant, and has a uniform summable two-region bound. To put the crossing constant in the exact Ruelle convention, append to each active spin a deterministic coordinate with value one. Its square supplies this constant, and the Gaussian-moment and bounded-cube lower normalization remain uniform. The periodic-family Ruelle proof cited in the identity note now gives
\[
 \mathbb E_{\nu_V}\exp\left(t\sum_{x\in I_0}\|\psi_x\|^2\right)
 \le C^{|I_0|}. \tag{4}
\]
Here all other cells are integrated with their actual weights, including the entire bare fermion body. This conclusion is uniform over the stated coarse family.

## Uniform positive smooth-branch Hessian

The additive error in (3) does not establish a Hessian bound. We obtain it by a separate linearization of the actual local maps. Denote by \(\mathcal F_p(U)=U_p\) the fine face matrices, by \(Q_e^{\rm g}(U)\) the smooth best gauge predictor (not the fermion averaging map), and by a dot their differential at \(E(V)\) in an arbitrary real variation \(v\) of the nonforest Pauli coordinates. Work first in any of the bounded physical support boxes, using its local flattening above. Repeated copies of a variable have separately transformed tangents with identical norms.

At the exactly flat comparison field \(I\), the following inequalities are the differentials of the corresponding squared chord estimates, obtained by applying them to a smooth curve through \(I\), dividing by its squared parameter, and taking the limit.

- For an internal link \(l\), the norm of \(\dot U_l\) is bounded by \(C\) times the square root of the local sum of \(\|\dot{\mathcal F}_p\|^2\).
- For a crossing link, \(\|\dot U_l-\dot T_e\|\) has the same bound on the two-cell fill support.
- The matrix difference \(\dot Q_e^{\rm g}-\dot T_e\) is bounded by \(C\) times the square root of the local sum of \(\|\dot{\mathcal F}_p\|^2\) on the fixed enlarged predictor patch, by (3) of the identity proof.

In the first two lines the forest links are fixed at identity. All four maps are analytic on a common finite patch neighborhood of \(I\) in the flattening frame. For \(\mathcal F,U_l,T_e\) this follows from matrix multiplication, and for \(Q^{\rm g}\) from the established analytic frame minimum and the nonzero polar predictor. Their first derivatives at the locally flattened staircase differ from those at \(I\) by at most \(C\delta\) times the local Euclidean size of \(v\), using a uniform bound on their second derivatives in this finite neighborhood. The differential chord inequalities therefore remain valid at the actual staircase in each support, with the extra \(C\delta\|v\|_{\rm local}\) term on the right. For the first line the left side remains exactly the individual link tangent norm. In each crossing comparison \(U_l,T_e,Q_e^{\rm g}\) have the same coarse endpoints in forest coordinates, and the local gauge frame is constant in the cells. Thus matrix differences of their differentials have a common gauge transformation, and their norms can be compared back in the original frame.

Now use \(\dot T_e=\dot Q_e^{\rm g}+(\dot T_e-\dot Q_e^{\rm g})\) and sum squares over all links with their fixed incidences. This gives
\[
 \|v\|\le C\left[\left(\sum_p\|\dot{\mathcal F}_p\|^2\right)^{1/2}
                 +\left(\sum_e\|\dot Q_e^{\rm g}\|^2\right)^{1/2}\right]
            +C\delta\|v\| .
\]
For smaller \(\delta_0\), absorb the last term. Differentiate the smooth energy
\(4[\mathcal S+\kappa\sum_e\operatorname{price}(V_e(Q_e^{\rm g})^{-1})]\) twice. The leading quadratic form is the sum of the two differential squares just controlled, with positive coefficients fixed by \(\kappa\) and the chord normalization. Each remaining term has one factor equal to a face or predictor defect at the staircase, hence \(O(\delta)\). Its other factor is the second derivative of a finite-support analytic map, bounded by \(C\|v\|_{\rm local}^2\). A uniform incidence count pays \(C\delta\|v\|^2\) in total. This proves a uniform positive Hessian interval \([a_0,a_1]\) for sufficiently small fixed \(\delta_0\); the upper bound uses the same finite-support derivative bound. Its range is fixed. This argument compares Hessians support by support and does not require flattening any retained holonomy globally.

## Replica connectivity around the staircase

At each real \(V\) use the finite polynomial whitening \(T_n\) of this smooth Hessian, and \(u=gT_n\phi\). Its weighted norms, inverse weighted norms and residual tails have uniform constants from \([a_0,a_1]\) and the finite range. Equation (4) supplies the simultaneous bad-cell tails in \(\phi\) by the same weighted transfer as in the identity case. Neither the hard Haar factors nor the actual tag factors move outside their exact support under this finite-range change.

Subtract the complete constant, linear and quadratic Taylor terms of each smooth-branch gauge term at \(u=0\) into the exact reference factors, inserting the corresponding local exponential correction on rough supports too. The constant is harmless. The full linear term after the change is a sum of singleton factors in \(\phi\), and consequently contributes zero to the replica connectivity budget. No claim about the shifted stationary minimizer is needed. On every good short hybrid, all branches are the same smooth analytic branches and independent of the frame tags. The remaining Taylor costs are \(O(g r^3)\) for a good threshold \(r\) at fixed \(n\). Short fine-Pfaffian and Haar corrections are \(O(g r)\) at every staircase center. Longer Pfaffian atoms are bounded uniformly by the positive pinned series of the identity proof. These bounds check every input of the same parameter selection and replica estimate with common constants. They establish for bounded observables supported on original cell sets \(X,Y\)
\[
 |\operatorname{Cov}_{\nu_V}(F,H)|
 \le C\|F\|_\infty\|H\|_\infty |X|\,|Y|\,
 e^{-c\,\operatorname{dist}(X,Y)}.
\]

This result is a first bare block statement on the coupled intrinsic domain \(\delta\le\min(\delta_0,g)\), with arbitrary retained holonomies. It does not bound the coarse integration outside that domain, the repeated interacting body, or all ordered W5 invoices for the actual physical source fields. The estimates derive from the fixed finite-support constructions. Run python3 -I -B verify_october_curved.py for the exact noncommuting staircase plaquette identities and thin-path frame checks. The finite replay checks the underlying geometry.
