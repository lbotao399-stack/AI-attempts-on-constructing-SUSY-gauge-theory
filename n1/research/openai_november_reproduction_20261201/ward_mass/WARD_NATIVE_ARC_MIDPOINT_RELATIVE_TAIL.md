# Relative error for omitting native AP midpoint cells

Use the [exact positive midpoint cells](WARD_NATIVE_ARC_MIDPOINT_CELL_DECOMPOSITION.md), with complete coherent adjoints and the same physical \(Z\). Write \(X_O=T^bOT^a\) and let the full propagated Gram be \(G(O,O)=\|X_O\|_{\rm HS}^2/Z\). No common-energy statement is made for individual masked cells.

Let \(0\preceq P_R\preceq1\) be the sum of the omitted effects at the right midpoint, and \(Q_R\) a physical spectral projection there. If
\[
 \|Q_RP_RQ_R\|\le\epsilon_R,\qquad
 \|X_O(1-Q_R)\|_{\rm HS}^2\le\eta_R\|X_O\|_{\rm HS}^2,
\]
then the relative right-only loss is at most \(F(\epsilon_R,\eta_R)\), where
\[
 F(\epsilon,\eta)=
 \begin{cases}
  (\sqrt{\epsilon(1-\eta)}+\sqrt{(1-\epsilon)\eta})^2,&
       \epsilon+\eta\le1,\\
  1,&\epsilon+\eta\ge1.
 \end{cases}
\]
This applies unchanged at the left by interchanging right and left multiplication. The fractions are in units of the **propagated** source, not its bare operator norm.

For proof, use Hilbert–Schmidt space, normalize \(X_O\) to a unit vector \(v\), and let \(v_L\) be its normalized projected vector. The effect \(E\) is right multiplication by \(P_R\). Put \(p=\langle v,Ev\rangle\), \(u=\langle v_L,Ev_L\rangle\), \(h=\|(1-Q_{\rm HS})v\|^2\). Cauchy–Schwarz applied to the two outcomes \(E,I-E\) yields
\[
 \sqrt{1-h}\le\sqrt{pu}+\sqrt{(1-p)(1-u)} .
\]
Writing these probabilities as squared sines gives \(\arcsin\sqrt p\le\arcsin\sqrt u+\arcsin\sqrt h\), capped at \(\pi/2\). Monotonicity proves the displayed bound and includes endpoint cases by continuity. It is sharp for the given two hypotheses: on the low branch take \(v=(\sqrt{1-\eta},\sqrt\eta)\) and \(E\) the projection onto \((\sqrt\epsilon,\sqrt{1-\epsilon})\); on the saturated branch take \(E\) the projection onto \(v\).

## Two-sided certificate, with a joint option

For all source combinations in a fixed finite span, certify the one-sided tail Grams by \(G_{{\rm high},i}\preceq\eta_i G\), \(i=L,R\). The positive-cell error then gives
\[
 0\preceq G-G_{\rm kept}
 \preceq \min(1,F(\epsilon_L,\eta_L)+F(\epsilon_R,\eta_R))\,G .
\]
The simultaneous low projection on Hilbert–Schmidt space is \(X\mapsto Q_L XQ_R\). If its complement has relative tail \(\eta_{LR}\) (bounded by \(\min(1,\eta_L+\eta_R)\), or measured jointly), another valid coefficient is
\[
 F\big(1-(1-\epsilon_L)(1-\epsilon_R),\,\eta_{LR}\big).
\]
Indeed the good-good effect is the product of the commuting good left/right effects. On the joint low subspace its compression is the tensor product of the two compressed good effects and has lower bound \((1-\epsilon_L)(1-\epsilon_R)\). Apply the same two-outcome inequality to its complement. Take the smaller of the union and joint certificates. Joint tails require no assumed independence of cells: they are just simultaneous orthogonal spectral projections on the original two legs.

## Inputs that can be checked with original transfer data

For \(\rho=T^N/\operatorname{Tr}T^N\) and \(Q=\mathbf1_{\rho\ge r}\), the bad-effect compression is bounded by \(\operatorname{Tr}(\rho P)/r\). This follows from \(rQ\preceq\rho\) and positive trace. It may be loose for large thermal rank; an audited direct compression is stronger. Rescale \(\|T\|=1\) for a spectral cutoff \(Q_R=\mathbf1_{-\log T\le E_*}\). For \(1\le d\le a\),
\[
 \|T^bOT^a(1-Q_R)\|_{\rm HS}^{2}
 \le e^{-2dE_*}\|T^bOT^{a-d}\|_{\rm HS}^{2}.
\]
Use **the same units** on both sides. The shortened-arc Gram \(G_{\rm short}\) needs its own certified data, as it is not an ordinary fixed-period clock shift. On the support of \(G\), a sufficient \(\eta_R\) is the upper bound of \(e^{-2dE_*}\|G^{-1/2}G_{\rm short}G^{-1/2}\|\), with \(G^{-1/2}\) the support inverse. The actual tail vanishes on the kernel of \(G\), so this check can be made on the support without pretending the shortened Gram vanishes on the same kernel. A directly measured original spectral tail is preferable if available. All these are Loewner conditions on the full source span, not merely inequalities on selected diagonal entries.

The adjacent checker independently verifies 18,252 exact rational angular projection comparisons. No physical compression, shortened-arc ratio or determinant margin has been established from these formulas.
