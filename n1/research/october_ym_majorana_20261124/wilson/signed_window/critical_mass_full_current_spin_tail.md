# The physical one-bond spin criterion for the full thermal Wilson current

For Li Botao, OpenAI Codex. Use the positive Gauss-invariant transfer $T=K^{1/2}vF K^{1/2}$ of the compact adjoint Wilson–Majorana theory with periodic space and antiperiodic time. On $N^4$, $g^2=K_0/\log N$, fixed $K_0>0$, $\beta=4/g^2$, take **any** real $m_N\to0$. This includes the [matched first-approach mass](critical_mass_matched_first_approach.md) without imposing its spectral mask on the signed thermal state. For the original bare current and clover–gluino probe in PR 105, including both electric half-clovers and both coherent creation/annihilation placements, one has
$$
 \sup_{3\le d_t\le N-3}
       g^{-2}|\langle S(x)O(y)\rangle_{m_N}|\le C_{K_0},\qquad
       g^{-2}|\langle |F_{0i}(x)|^2\rangle_{m_N}|\le C_{K_0}
                                                                    \tag{1}
$$
for all large $N$. The estimate holds uniformly at every real time fraction of the separated transfer terms after their own finite half-step offsets are retained. The high-angular-momentum kinetic truncation described there has vanishing pairing error for the canonically scaled separated pair at every such fraction. The first bound also holds for two separated current components having the same transfer decomposition and local bounded commutator/magnetic rows in that calculation.

**Identification of the measured label.** In [PR 105, §§1–3, (2)–(5), at its proof revision](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2ffcf47e2378999c739d8c9805d4fd8bcd8c1861/n1/research/wilson_physical_flux_current/README.md) the one-bond label $l$ is the integer with spin $l/2$ in the positive physical state $\rho=T^N/\operatorname{Tr}_{\rm phys}T^N$. The dimension $d$ in [the untruncated Casimir estimate](signed_electric_casimir_tail.md) is $d=l+1$ in this same kinetic-centered state, with the same unmodified spatial Fock density and Gauss projection. Thus the latter theorem gives
$$
 \frac1\beta\operatorname{Tr}_{\rm phys}\rho\, l(l+2)\longrightarrow\frac32,
 \qquad
 \frac1\beta\operatorname{Tr}_{\rm phys}\rho\,l^2\mathbf1_{l>\lceil A\beta\rceil}
                              \longrightarrow0                         \tag{2}
$$
for every fixed $A>0$, since $l(l+2)=d^2-1$. The input is the full original signed thermal normalization, irrespective of the normalized absolute gauge-law variation at $m_N$.

For the one-bond operator $w=l\mathbf1_{l>\lceil A\beta\rceil}$, [PR 105, (15)–(17)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/2ffcf47e2378999c739d8c9805d4fd8bcd8c1861/n1/research/wilson_physical_flux_current/midpoint.md) defines $M(u)=\|\rho^{u/2}w^u\|_{2/u}^{2/u}$ for $0<u\le1$, with the Schatten exponent $2/u$. Its interpolation gives $M(u)\le M(1)=\operatorname{Tr}\rho w^2$. Consequently $\sup_u M(u)/\beta\to0$. In its midpoint distribution $p(l,k)=\|P_l\rho^{1/2}P_k\|_2^2$, the same bound also follows immediately from $2lk\le l^2+k^2$ and the two identical one-bond marginals. In particular the discarded kinetic row $Y$ in that paper's normalization obeys
$$
 \sup_{0<s<1}\|\rho^{s/2}Y\rho^{(1-s)/2}\|_2^2
           \le C M(1)/\beta=o(1).                                   \tag{3}
$$
At either endpoint the squared thermal norms have this same bound since the canonical row commutes with its bond's spin projection and the restricted generator is bounded by a fixed multiple of $l$. The finite sum over bonds, colors, spin components, and coherent placements keeps (3). The full kinetic row has bounded squared thermal norms by the first part of (2); its retained row has the same bound. The full commutator of the slice density and the magnetic rows have the bounded two thermal norms proved in PR 105 §1. Cauchy–Schwarz for the two thermal sandwiches therefore proves the separated inequality in (1), and inserting one discarded row gives a uniform $o(1)$ pairing error. No inverse purity or longer-period partition comparison enters this conclusion.

For the coincident scalar term use the exact contact argument directly after (5) in the same proof. The diagonal expectation of a squared angular generator is at most $C\mathbb E_\rho l(l+2)=O(\beta)$, also for the finite incident sum by quadratic Cauchy–Schwarz. The colored intermediate $X=\operatorname{Tr}(P T^{N-1}D^\dagger TD)/\operatorname{Tr}_{\rm phys}T^N$ is nonnegative; its difference from the corresponding diagonal is bounded by $C\sqrt{\beta X}$ by the slice commutator estimate, with $P$ the neutral projector. Thus $X\le2\,O(\beta)+C'\beta$. Substitution in that original contact identity gives the second inequality in (1), including the original vacuum contractions.

The powers in (1) are the canonical lattice factors $1/g$ per curvature–gluino row and $1/g^2$ for the scalar clover square. Restoring engineering units at fine spacing $a=\ell/N$ contributes $a^{-7/2}$ per unsmeared curvature–gluino before renormalization, or $a^{-7}$ to its pair. Equation (1) gives an upper bound on this lattice normalization at every vanishing real mass. It supplies neither the sign/zero of the separated soft Ward combination nor a physical renormalization or a lower overlap, and does not address the all-degree normalized infrared/source estimate. The finite-matrix norm-resolvent theorem (10) in the cited PR compares two operators at the same cutoff and subtracts their respective vacuum energies; it supplies no existence or common sign bracket as $N$ varies.
