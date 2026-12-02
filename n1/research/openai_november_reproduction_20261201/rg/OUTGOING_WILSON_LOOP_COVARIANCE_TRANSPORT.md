# Literal outgoing Haar noise and transport of Wilson-loop covariance

Use the original normalized final draw \(V_e=H_e Q_e\) with independent conjugation- and inversion-invariant \(H_e\) at coupling \(\kappa\), conditional on the incoming history. First assume all incoming amplitude factors are independent of these draws, as in [the actual retained stiffness estimator](ACTUAL_RETAINED_TRANSVERSE_STIFFNESS_ESTIMATOR.md). For SU(2) representation \(j\), define \(a_j=\mathbb E\chi_j(H)/(2j+1)\). By conjugation invariance and irreducibility \(\mathbb E D_j(H)=a_j I\); inversion has the same mean. For a loop \(C\) using each geometric edge once, integrate each noise independently to obtain
\[
 \mathbb E[\chi_j(V_C)\mid\text{incoming}]=a_j^{|C|}\chi_j(Q_C).
\]
For two edge-disjoint loops the conditional expectation of the product factors. Taking the actual incoming expectations, normalized by the same signed partition if applicable, gives the exact connected identity
\[
 \operatorname{Cov}_{\rm out}(\chi_j(V_C),\chi_l(V_D))
 =a_j^{|C|}a_l^{|D|}\operatorname{Cov}_{\rm in}(\chi_j(Q_C),\chi_l(Q_D)).
\]
No incoming positivity is required for that algebra, only a nonzero partition and integrability. This concerns the unconditioned outgoing marginal, not a prescribed flat output. Since \(a_j\to1\) for fixed \(j\) at large \(\kappa\), the final kernel offers no mechanism to infer or impose correlation decay between distant predictors. Positivity of the angular comparison input also gives a lower bound \(1-a_{1/2}^4\) for the outgoing expected fundamental plaquette deficit.

A complementary floor for literal outgoing orbit energy uses [the disjoint plaquette argument](FLAT_POSTERIOR_FRESH_LINK_FRUSTRATION.md), now without requiring predictors themselves to be fresh. Condition on incoming data and all but one literal outgoing link; its reference law is the exact own-link heatbath. If terminal lift/contact depends on the draw and changing this draw is local in \(O(1)\) terminal blocks with the standard positive angular lower form, the same two-way terminal block comparison gives a normalized one-link likelihood ratio \(B\le(2+L)^C\). For incoming-only amplitude \(B=1\). With \(cM^4\) edge-disjoint plaquettes and one selected edge per plaquette, the conditional small-ball proof gives
\[
 \Pr_{\rm ang}\{e(V)<cM^4/[(1+\kappa)B^{2/3}]\}\le e^{-c'M^4}.
\]
Only the one-link likelihood premise, not joint conditional independence of the reweighted links, is used. When integrated angular total-variation restoration holds, the same rare-event signed mass is bounded in absolute value with the additive restoration error. This does not estimate prescribed-flat covariance, the incoming predictors at arbitrary widths, or the original signed critical law.
