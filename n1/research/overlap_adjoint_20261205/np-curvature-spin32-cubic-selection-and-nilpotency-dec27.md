# A distinct nonperturbative cubic-gluino channel for the highest-spin curvature square

27 December 2026 UTC. Research-only structural target for pure 4d N=1 SU(2), not an interacting lift or value of an NP coefficient. Inputs: current common-schedule local action construction and fixed-dimension polynomial field quotient (the exact physical comparison and all coincident contacts remain separate). Use left Weyl spinor conventions S_+=(1/2,0), S_-=(0,1/2); engineering weights d(F)=2, d(D)=1, d(lambda)=d(bar lambda)=3/2. Choose a left charge Q_alpha with axial R=-1, lambda R=+1 and bar lambda R=-1. If the project's Q denotes the opposite chirality, use the conjugate statement below. This choice must be matched explicitly to the user's holomorphic convention.

## 1. Representation and exact polynomial basis

Let O_{alpha beta gamma delta}=tr(F_{(alpha beta} F_{gamma delta)}) with F_{alpha beta}=(1,0), parentheses normalized. Its type is (2,0) and weight 4. The local Q action has weight <= 9/2 if the common filtration holds. In this section take the state-independent gauge-invariant polynomial local quotient with exact discrete R phase Z_4 (ordinary regulator sector covariance, not a single-vacuum symmetry implementation), modulo the already verified separated field equations. No claim about arbitrary point-contact representatives.

S_+ tensor Sym^4 S_+ = Sym^5 S_+ plus Sym^3 S_+. In particular Q_+ O_{++++} is the highest weight of (5/2,0); Q_- O_{++++} can contain the weight +3/2 of either summand. The only possible independent odd polynomial structures at exact dimension 9/2 are one fermion with F,D (where D may act on either factor), three fermions without derivatives, or three derivatives on a single adjoint fermion. The last trace is zero for a simple gauge algebra. Gauge singlets with two nontrivial adjoint factors use the invariant Killing pairing.

F_+ D bar lambda has one (3/2,0) component; F_- D bar lambda and either F D lambda have none. No F D fermion has (5/2,0). At lower weight, F_+ lambda does have (3/2,0), but its R=+1 differs from -1 modulo 4. A trace of one fermion and any derivatives vanishes. Three-fermion words cannot have (5/2,0), and (3/2,0) requires three left gluinos. For SU(2), the unique invariant in adjoint tensor cubed is epsilon_{abc}; anticommutation then forces the spin tensor to be symmetric. Thus
$
T_{\alpha\beta\gamma}=\epsilon_{abc}\,\lambda^a_{(\alpha}\lambda^b_\beta\lambda^c_{\gamma)}
$
is a single spin-3/2 multiplet, with R=+3=-1 mod 4. In particular T_{+++}=6 lambda^1_+ lambda^2_+ lambda^3_+ is NONZERO in the exterior polynomial algebra. Exact finite checker: gauge kernel in exterior^3(C^3 tensor C^2) has dimension 4, one state at each twice-spin weight -3,-1,1,3; the highest component and all three lowering descendants are independent. This is not a claim that T survives the interacting state-null quotient.

Define
$
A_{\alpha\beta\gamma}=\operatorname{tr}\bigl(F_{(\alpha\beta}D_{\gamma)\dot\rho}\bar\lambda^{\dot\rho}\bigr),\quad
B_{\alpha\beta\gamma}=\operatorname{tr}\bigl((D_{(\alpha\dot\rho}F_{\beta\gamma)})\bar\lambda^{\dot\rho}\bigr).
$
On the separated massless field equation A=0, while B is the indicated ordinary derivative of tr(F bar lambda) minus A. B need not be zero in the local algebra; do not discard total derivatives if the observable has a profile. These two exhaust the F D bar lambda top-spin tensors. Consequently in this finite, discrete-covariant, separated polynomial quotient,
$
Q_\rho O_{\alpha\beta\gamma\delta}
=\epsilon_{\rho(\alpha}\bigl(c_B B_{\beta\gamma\delta)}+c_T T_{\beta\gamma\delta)}\bigr).
$
with convention-dependent scalar factors, subject to possible quotient dependencies. This means Q_+ O_{++++}=0, and Q_- O_{++++} lies in span(B_{+++},T_{+++}). If the selected-vacuum reconstruction or normalization has not been proved covariant under the discrete R action on the family of sectors, lower-weight terms may require separate bookkeeping; do not assert this classification in a state-dependent scheme which explicitly breaks that covariance. If the chosen charge instead has type S_- and R=+1, its target is (2,1/2): no cubic gluino tensor can have that spin; conjugating the curvature chirality gives the analogous cubic channel.

## 2. Why T is genuinely an integer-axial-charge target

The massless perturbation series about trivial topology preserves the axial grading of source monomials (gauge-fermion vertices have equal numbers of lambda and bar lambda). B has R=-1; T has R=+3, four units different. The integrated anomalous measure permits this shift at nonzero index, consistent with Z_4. Thus perturbative matching in an integer-charge-preserving scheme gives c_T^{pert}=0, with no conclusion about its exact NP value. One should not mistake an instanton scale for proof of a finite NP coefficient; for example local reference-normalized coefficients can depend on dimensionless Lambda/mu even without a monomial of lower engineering dimension. Conversely a coefficient assigned to T depends on the fixed source/operator normalization because a finite NP mixing B -> B+f T is compatible with exact discrete charge. Fix the original lattice source continuation or another stated nonperturbative renormalization scheme before asking whether c_T is nonzero.

For a fixed finite massless overlap lattice with the literal axial signed index nu=n_+-n_-, chiral source transport and source-saturated Pfaffian can impose a stronger sector selection. With the convention J_alpha charge -1, the ordered localized flux Q_- O_{++++} paired with conjugate cubic source T-bar has total axial charge -4; integer-charge components select nu=-4 (opposite orientation changes both signs). The perturbative sector nu=0 contribution to this numerator is zero exactly. This is a route to isolate nontrivial topology without a constant supercharge on the AP torus. It does not make the raw nonzero sector matrix element a new local operator correction: the known B source paired with T-bar has the SAME total charge and can saturate the same zero modes. At zero gluino mass, use the full partition and saturated numerator, never divide by the vanishing source-free sector partition. See `np-cubic-probe-index-selection-dec27.md` for the literal overlap Jacobian and oriented Pfaffian coefficient.

## 3. A normalized operator-coefficient observable (not a raw sector signal)

Use actual separated reflected source vectors b,t corresponding to B,T on the SAME physical profile and same cutoff/history, and u for the localized Ward action. Let G_{ij}=<w_i,w_j> and v_i=<w_i,u> where indices B,T and first slot is antilinear. Supposing the projected local field is in this span and G is positive definite, then exact finite linear algebra gives
$
 c_T=\frac{v_T-G_{TB}G_{BB}^{-1}v_B}{G_{TT}-G_{TB}G_{BB}^{-1}G_{BT}}.
$
For multiple perturbative rows replace b by the complete B-subspace and use the block Schur complement. This kills any source-normalized B contribution, including its topologically nonzero cross pairing. At free separated order B creates a gauge boson plus one antigluino while T creates three gluinos, so their nonzero suitable free reflected vectors are orthogonal. A true physical read requires the same-history renormalized Gram to remain nondegenerate in the desired limit, source contacts controlled, and any null rows handled first. In particular a finite index-sector numerator alone is not a measurement of c_T. This construction gives an identifiable scheme-defined NP observable, and avoids dividing by an isolated nontrivial-topology measure. No full lattice limit or numerical estimate here.

## 4. Strong check from same-chiral nilpotency

The earlier #946 current-multiplet construction has an additional exact chain identity of the schematic form qK=uO+v epsilon U and qR=J, implying q_- O=kappa D on the common physical domain (see the exact current-main theorem `overlap_np_curvature_square_dec26.md`, blob 5e5d406f551f0750448c130d11b67620af3e2341, and `np-cubic-same-history-gram-source-audit-dec27.md`). If the exact nonperturbatively normalized D is literally the continuation of B used here, a nonzero cubic Schur residual is excluded under those hypotheses; it would test a source mismatch or failure of that chain, not coexist with it as an independent correction. In fact if B_desc is defined as the derivative of the common matched unique weight-7/2 (1,1/2) current component, the no-independent-cubic theorem is exact in that descendant scheme. The new representation-theoretic channel is a target for comparing the exact D with its independently continued raw polynomial representative B_raw. Algebra Thm 4(33) implies q_+D=0 exactly. In a different raw scheme B_raw=zD+fT, one obtains q_-O=(kappa/z)B_raw−(kappa f/z)T and q_+B_raw=f q_+T. A nonzero Schur residual here measures f, not a new independent physical direction. A mere free/one-loop matching of D and B is insufficient to conclude equality in the full exact source algebra.

The absence of a (5/2,0) weight <=9/2 polynomial is independent of the axial charge. Hence Q_+ O_{++++}=0 within the exact weight-filtered polynomial action above. On the physical separated local domain where same-chiral anticommutator vanishes (ordinary sector, no wall charge), {Q_+,Q_-}=0 now enforces
$
 c_B Q_+ B_{+++}+c_T Q_+ T_{+++}=0 .
$
At flat tree level Q_+ lambda_+=k F_{++} (k nonzero) and Q_+ acting on the triple gives
$
Q_+T_{+++}=3k\,\epsilon_{abc} F^a_{++}\lambda^b_+\lambda^c_+
$
by the graded derivation and antisymmetric color tensor. It is a nonzero free polynomial, admitting separated probes in the free Fock quotient. On the other hand Q_+B has weight <=5 and type (2,0), integer R=-2 at perturbative level. Two right gluinos with two derivatives have left spin at most 1; an additional curvature replacing two derivatives likewise gives at most left spin 1. Bosonic zero-fermion words have R=0; four gluinos already weight 6. So no integer R=-2 (2,0) gauge-invariant polynomial of weight <=5. The perturbative Q_+B projection is zero to all orders in this filtration. Exact discrete R permits R=+2 words at weight 5, including F_+ lambda lambda and derivative two-left-fermion tensors. Do not assume that only the former survives. If an actual normalized separated probe L has L(Q_+T) nonzero, nilpotency gives the exact alternative diagnostic in the same conventions
$
 c_T=-c_B\frac{L(Q_+B)}{L(Q_+T)}.
$
All other independent weight-five projections must satisfy the same linear dependence, a strong cross-check. This also shows it is impossible merely to append a nonzero cubic correction while continuing to set Q_+B=0 in the exact physical quotient if Q_+T is nonzero there. An NP contribution in the dimension-9/2 action would necessarily have the compensating NP action on B (or invalidate one of the stated domain/filtration/covariance assumptions). This is a structural detection strategy, not a calculation of the nonperturbative coefficient. In the phase-rotated completed-source convention proposed in PR 1000 (pending independent review), a coefficient from input integer charge -1 to output +3 carries e^{-i theta}, whereas the B coefficient does not. That would be an extra exact phase cross-check, not a proof of a nonzero NP amplitude.

Conventions and citations: axial measure and integer saturation use the actual overlap source construction, not a perturbative local triangle alone. See the exact companion signed sector note. Historical nonperturbative SYM background: [Ambrosetti, Arnold, Derendinger and Hartong, gauge coupling field, currents and anomalies, arXiv:1607.08646](https://arxiv.org/abs/1607.08646); no use of its effective-action assumptions for the representation/Gram identities above. The code checks only exact representation/exterior algebra, not interacting correlators.
