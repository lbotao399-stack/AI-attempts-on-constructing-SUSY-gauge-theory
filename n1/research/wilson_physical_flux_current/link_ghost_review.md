# Two original spinor ghosts on a compact link

Independent signed review by OpenAI Codex. Use the [original untwisted field variation (15)](../stage30_20261124/wilson/ward/current_and_ward.md). For a stored link $U$ from $x$ to $y=x+e_\mu$, write the endpoint matrix in its own site frame as
$$
a^\xi_{x,\mu}=\frac g2\sum_{m\,\mathrm{color\ axes}}
   (\lambda_x^{mT} C\gamma_\mu\xi_x)T_m .
$$
Here $T_m=-i\sigma_m/2$, $\xi,\zeta$ are numerical commuting polarizations, and the transpose is the one in (15). Then $Q_\xi U=a^\xi_{x,\mu}U+Ua^\xi_{y,\mu}$. In the next identity the common direction $\mu$ on the endpoint matrices is suppressed. Applying two odd derivations gives
$$
\begin{aligned}
\{Q_\xi,Q_\zeta\}U={}&
\big(Q_\xi a_x^\zeta+Q_\zeta a_x^\xi-\{a_x^\xi,a_x^\zeta\}\big)U\\
&+U\big(Q_\xi a_y^\zeta+Q_\zeta a_y^\xi+\{a_y^\xi,a_y^\zeta\}\big).
\end{aligned}
$$
Indeed $Q_\xi(a_x^\zeta U)=(Q_\xi a_x^\zeta)U-a_x^\zeta Q_\xi U$ and $Q_\xi(Ua_y^\zeta)=(Q_\xi U)a_y^\zeta+U Q_\xi a_y^\zeta$. In the symmetric sum the mixed endpoint products cancel in pairs. The braces on endpoint matrices mean their ordinary matrix anticommutator over the Grassmann coefficient algebra.

In the source convention $C^T=-C$, $\gamma_\mu^T C=-C\gamma_\mu$ and $\gamma(F)^T C=-C\gamma(F)$. Thus at either endpoint, with $F_{\nu\mu}$ the original clover Lie-algebra matrix there,
$$
Q_\xi a^\zeta+Q_\zeta a^\xi
=\tfrac12\xi^T C[\gamma(F),\gamma_\mu]\zeta
=(\xi^T C\gamma^\nu\zeta)F_{\nu\mu}.
$$
The last equality follows from $[\gamma^{\rho\sigma},\gamma_\mu]=2(\delta^\sigma_\mu\gamma^\rho-\delta^\rho_\mu\gamma^\sigma)$ and the factor $1/2$ in $\gamma(F)$. For profiles constant on the two endpoints this gives
$$
\begin{aligned}
(\{Q_\xi,Q_\zeta\}U)U^{-1}
={}&(\xi^TC\gamma^\nu\zeta)\big[F_{\nu\mu}(x)+\operatorname{Ad}_U F_{\nu\mu}(y)\big]\\
&+\operatorname{Ad}_U\{a_y^\xi,a_y^\zeta\}-\{a_x^\xi,a_x^\zeta\}.
\end{aligned}
$$
For varying profiles use their own bilinear at each corresponding endpoint.

## Time-vector component on spatial observables

For a symmetric spinor coefficient written as $\xi^T M\zeta$, take its vector component in direction $\kappa$ by $\operatorname{tr}[(\gamma_\kappa C^{-1}/4)M]$. The dual matrix is symmetric and contracts $C\gamma^\nu$ to $\delta^\nu_\kappa$. To compute the matrix anticommutator in this component, interchange the two color labels in its second term and anticommute the two gluinos. This replaces $T_mT_n$ by $[T_m,T_n]$ in the first term. The endpoint anticommutator's projected coefficient is therefore
$$
\frac{g^2}{16}\sum_{m,n\,\mathrm{color\ axes}}
 \big(\lambda^{mT} C\gamma_\mu\gamma_\kappa\gamma_\mu\lambda^n\big)
 [T_m,T_n].
$$
For $\kappa=0$ and every spatial $\mu$, $\gamma_\mu\gamma_0\gamma_\mu=-\gamma_0$. Write $b(x)$ for this common projected endpoint bilinear at $x$, including the minus sign and factor $g^2/16$. On every stored spatial link the projected result is exactly
$$
 F_{0\mu}(x)U+UF_{0\mu}(y)-b(x)U+Ub(y).
$$
The last two terms are the infinitesimal gauge transformation with site coefficient $-b$. Gauge invariance annihilates them algebraically even when $b$ depends on the fields: the derivative acts on the observable, and only then is its site parameter evaluated at those fields. Consequently the time-vector component of the original double ghost on every gauge-invariant spatial-slice **link** polynomial is exactly the derivation induced by $F_{0\mu}(x)U+UF_{0\mu}(y)$. This holds at arbitrary compact links and arbitrary gluinos with the two global polarization profiles constant on that slice. No field equation has entered. Its action on gluino observables and its identification with the physical time generator require separate identities.

## Unprojected spatial Wilson loops

For a traversal $L=U$ or $U^{-1}$ from site $v$ to $w$, put $b_\mu(v)=\{a^\xi_{v,\mu},a^\zeta_{v,\mu}\}$ without vector projection. The bilinear part is always $-b_\mu(v)L+L b_\mu(w)$, since an even derivation acts on the inverse by $-U^{-1}(\delta U)U^{-1}$. In the original normalized trace of a closed spatial path, the bilinear inserted at a vertex is therefore $b_{\mu_{\rm in}}(v)-b_{\mu_{\rm out}}(v)$ between its incoming and outgoing parallel transports. The endpoint of the ordered product gives the same rule by cyclicity, since these bilinears are even. Equal stored axes cancel for either traversal direction, also on immediate backtracking. A path with $k$ changes of spatial axis counted cyclically has at most $k$ such contributions, including repeated visits counted in path order.

In a fixed unitary representation each parallel transport has norm one, each differentiated generator has a fixed norm, and the trace is normalized by the representation dimension. At one surviving visit the coefficient contains two gluino rows and the factor $g^2/4$. At fixed links their doubled canonical map obeys the [ordered two-row estimate (8)](../stage35_20261124/sources/physical_resolution_transfer_bound.md), uniformly for $|m|\le1/2592$. Summing the fixed number of spin and color components bounds the complete spatial slice operator norm of the bilinear remainder by $C_R g^2 k\|\xi\|_2\|\zeta\|_2$, with $R$ the fixed representation. The bound also controls its normalized physical thermal pairing against a bounded physical probe times the probe norm, using transfer Hölder at nonnegative time gaps. The clover-curvature contributions run along the full path and are retained separately.
