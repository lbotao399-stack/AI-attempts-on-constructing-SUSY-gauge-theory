# The quadratic terminal-field action in the signed clamped forest window

Independent scientific review for issue 149, 29 November 2026. Fix a funded October calendar, its physical period, and any nonempty fine-to-coarse prefix. Sample the gauge history with the published transition kernels and integrate the terminal gauge field. In its normalized Majorana extension keep the terminal field $\chi$ as an external Grassmann variable until extracting degree two at $\chi=0$. This gives a quadratic coefficient of the integrated terminal-field action in the spin-color normalization of the composed kernel. [Normalized composed kernel, (5)–(13)][composition]

**Coefficient before division.** Write $L$ for the product of blocking factors, $\ell$ for the last factor, $Q_L$ for the composed real spin-trivial average, and $c_L$ for its positive terminal contact. The original fine Wilson matrix is $D_W(m)$. The fine and terminal charge matrices $C_f,C_c$ are unitary skew matrices. On compact real gauge links $Q_L^\dagger=Q_L^T$ and $Q_L C_f=C_c Q_L$. The original kernel with the incoming Majorana field $\lambda$ is
$$
 \det(c_L)^{1/2}
 \exp\!\left[-\tfrac12(\chi-L^{-1/2}Q_L\lambda)^T
 C_c c_L^{-1}(\chi-L^{-1/2}Q_L\lambda)\right],
 \quad
 \ell^{-1}I\le c_L\le3I/(2\ell),\quad \|Q_L\|\le1.
$$
The contact is spin-trivial and commutes with $C_c$. Put
$$
 A=D_W(m)+L^{-1}Q_L^\dagger c_L^{-1}Q_L,\qquad
 P=\frac{\operatorname{Pf}(C_f A)}{\operatorname{Pf}(C_f)} .
$$
Completing the fine skew Gaussian when $A$ is invertible multiplies the clamped scalar $\det(c_L)^{1/2}P$ by an even terminal polynomial with quadratic term $-\chi^T C_cG_L^{-1}\chi/2$, where
$$
 G_L^{-1}=c_L^{-1}-L^{-1}c_L^{-1}Q_L A^{-1}Q_L^\dagger c_L^{-1}.
$$
To extract the actual history coefficient on all fields, replace $P G_L^{-1}$ by
$$
 P c_L^{-1}
 -L^{-1} c_L^{-1}Q_L
 \left[\frac{\operatorname{Pf}(C_f A)(C_f A)^{-1}}{\operatorname{Pf}(C_f)}\right]
 C_f Q_L^\dagger c_L^{-1}.                                             \tag{1}
$$
The bracket is the Pfaffian first-cofactor matrix, with signed complementary Pfaffians as entries. It extends polynomially through singular $C_f A$, as seen by differentiating the Pfaffian polynomial on invertible skew matrices and extending the identity. The right multiplication by $C_f$ recovers $P A^{-1}$ on invertible histories. Equation (1) follows coefficientwise without an inverse of the original bare or clamped matrix. [Physical odd-ratio normalization, (1)–(7)][odd]

Let $d\nu$ be the original Wilson weight times product Haar and the normalized gauge transitions, with $\det(c_L)^{1/2}$ included once. The signed clamped partition is $Z=\int P\,d\nu$. Denote the integral of (1) divided by $Z$ by $\langle G_L^{-1}\rangle$; for $c_L^{-1}$ the signed mean is $\langle c_L^{-1}\rangle=Z^{-1}\int P c_L^{-1}d\nu$. The integrated terminal polynomial, divided by $Z$, begins with $1-\chi^TC_c\langle G_L^{-1}\rangle\chi/2$. Its odd degrees vanish by fermion parity. Consequently its negative logarithm has quadratic term $+\chi^TC_c\langle G_L^{-1}\rangle\chi/2$, and in ordered left differentiation $\partial_{\chi_j}\partial_{\chi_i}$ its Hessian at zero is $(C_c\langle G_L^{-1}\rangle)_{ij}$ for terminal component labels $i,j$. This use of the logarithm needs only the nonzero integrated scalar. A historywise logarithm at a Pfaffian zero is undefined; equation (1) determines the coefficient there. The statement concerns terminal-field differentiation after gauge integration.

**Pointwise bound on the common good event.** Let $\beta$ denote the original Wilson stiffness. Take any fixed $0\le b_0<2/x$ in the unmodified October flat-entropy mass theorem and $m\ge-b_0/\beta$. Here $x$ is its flat-entropy root. Choose the forest parameters $b_0<u<2/x$, $0<\theta<1$ and $h'=((1-\theta)u-b_0)/\beta>0$. On the event $G$ that every Neumann rectangle passes its test, $\operatorname{Re}D_W(m)\ge h'I$ for all seams. For any terminal vector $y$ choose the fine vector
$$
 x_f=A^{-1}L^{-1/2}Q_L^\dagger c_L^{-1}y .
$$
The joint fine/terminal precision has diagonal blocks $A,c_L^{-1}$ and off-diagonal blocks $-L^{-1/2}Q_L^\dagger c_L^{-1},-L^{-1/2}c_L^{-1}Q_L$. Its fine output vanishes at $(x_f,y)$, so, in the original Hermitian inner products,
$$
 \operatorname{Re}\langle y,G_L^{-1}y\rangle
 =\operatorname{Re}\langle x_f,D_W(m)x_f\rangle+
 \|c_L^{-1/2}(y-L^{-1/2}Q_L x_f)\|^2 .
$$
Multiply the triangle inequality for $\|y\|$ by weighted Cauchy–Schwarz. Explicitly,
$$
 \|y\|^2\le
 \left(\|c_L\|+\frac{\|Q_L\|^2}{Lh'}\right)
 \left[\|c_L^{-1/2}(y-L^{-1/2}Q_L x_f)\|^2+h'\|x_f\|^2\right].
$$
Thus $\operatorname{Re}G_L^{-1}\ge[3/(2\ell)+1/(Lh')]^{-1}I$ on $G$. The elimination vector solves the original nonselfadjoint fine block equation. [Funded forest mass margin][funded] · [Flat-entropy improvement][flat]

**Exceptional signed contribution.** Under the positive adaptive mass law, every fine first-cofactor of two unit rows divided by the adaptive vacuum has absolute value at most $(h')^{-1}$. Removing the adaptive mass on the flagged sites gives the factor $(1+C_\theta u/\beta)^{6V_{\rm bad}}$ where $V_{\rm bad}$ is their total volume. Its expectation restricted to $G^c$ is $\xi\le Ce^{-c\beta^2}$ uniformly over all prefixes. The signed body and absolute first-cofactor estimates in units of the true clamped $Z$ thus give
$$
 \frac1Z\int_{G^c}|P|\,d\nu\le C\xi,\qquad
 \frac1Z\int_{G^c}\|P A^{-1}\|\,d\nu\le C(h')^{-1}\xi,\qquad
 \frac1Z\int\|P A^{-1}\|\,d\nu\le (h')^{-1}(1+C\xi).
$$
Here $P A^{-1}$ denotes the polynomial in (1) and the norm is the operator norm on the fine space. Its matrix elements are the mixed two-row evaluations with a unitary charge on one end, so taking the supremum is covered by the full first-cofactor bound, independently of fine or terminal dimension. The same charge identity applies when the two outer rows depend on the gauge history. The positive adaptive partition divided by $Z$ is $1+O(\xi)$. [Exceptional auxiliary weight and complete source norm][restore]

Since $\|c_L^{-1}\|\le\ell$, the operator norm of the integral of (1) over $G^c$ divided by $Z$ is at most $C\ell(1+\ell/(Lh'))e^{-c\beta^2}$. On $G$ the vacuum orientation is positive and $Z^{-1}\int_G P\,d\nu\ge1-C\xi$. Combining the two estimates yields
$$
 \operatorname{Re}\langle G_L^{-1}\rangle\ge
 \left[\left(\frac3{2\ell}+\frac1{Lh'}\right)^{-1}
 - C\ell\left(1+\frac{\ell}{Lh'}\right)e^{-c\beta^2}\right]I .       \tag{2}
$$
The relative subtraction in (2) is at most $C(1+(h')^{-1})^2e^{-c\beta^2}$ because $\ell\le L$, so the lower bound is positive eventually, uniformly over prefixes. For the unscaled difference from the *signed* contact mean use the last, unrestricted first-cofactor integral directly in (1):
$$
 \big\|\langle G_L^{-1}\rangle-\langle c_L^{-1}\rangle\big\|
 \le \frac{\ell^2}{Lh'}(1+Ce^{-c\beta^2}).                          \tag{3}
$$
At a fixed output level of the selected calendar, its side $N_{\rm out}$ and last factor $\ell$ are fixed while $L=N/N_{\rm out}$. At physical running (3) is $O(\log N/N)$ for the unscaled precision. If only the integer output side is fixed on this same calendar, the fitted patch radius bounds the final stage index by $N_{\rm out}/100$, and the stage-factor function takes finitely many values on that range. The comparison is to the contact mean at the same fine cutoff. The separately proposed averaged ratio-three second-step fermion operator includes a subsequent blocking penalty and its own gauge conditioning. [Actual calendar data and fitted stage conditions][calendar]

[composition]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcca26f87e9dd50114da3be53f0aa06591ec14cc/n1/research/cliff40_20261126/01/composed_kernel_and_gap.md
[odd]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a901387556ac578738baa8c5e0c5360bcc865656/n1/research/october_route_20261125/w5_soul_step/conditional_measure/odd_ratio_and_complex_tube.md
[funded]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/funded_forest_mass_window.md
[flat]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/flat_plaquette_forest_mass.md
[restore]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/5c12a45b9af8253e236a7a7b3513906907ccb7db/n1/research/october_ym_majorana_20261124/wilson/averaged_gap/funded_forced_sources_review.md
[calendar]: https://github.com/yang-mills-group/OpenAI-YM-20261028/blob/3456e5e75cf8d4cd558955a5c7638fba2d68f464/YM/RG/History.lean#L86-L118
