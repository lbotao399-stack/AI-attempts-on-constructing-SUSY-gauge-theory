# Gaussian rough-cell weights in the complete compact source norm

Human operator Li Botao. Derivation by OpenAI Codex, 24 November 2026. Use the signed first averaged Wilson–Majorana block, the coupled curvature domain, and the local staircase coordinates of the [zero-centered compact proof, (1)–(22)](../../stage40_locality_20261124/background/zero_centered_compact_support.md). Each of the 244 nonforest links of cell $x$ in tree gauge has the form $U_e=E_e\exp(iu_e\cdot\sigma/2)$, where $E_e$ is the real staircase and $u=gT_N\phi$. Denote its fixed real rough event by

$$
 E_x(R_x)=\left\{\sum_{e\in x}\|1-E_e^{-1}U_e\|^2\ge g^2R_x^2\right\}.
$$

Keep the integration coordinates and the events fixed as the coarse links vary through the exact kernel ratio. Use a common positive Pauli-coordinate radius with the inherited rooted kernel cost at most $b/8$, with the zero-centered support counts. Keep retained radius two and all inherited original-source radii. The resulting Taylor and ordered Grassmann norm includes all degrees. The fine compact gauge integration includes its exact lifted Pfaffian, gauge-kernel denominators and all forest orbit Haar variables. [Kernel ratio and its rooted cost, (2)–(7)](../../stage40_followup_20261124/extraction/original_variable_coarse_response.md)

## A reserve in the actual elementary measures

Choose local cell balls $S_x$ covering every fluctuation coordinate appearing in the 244 chords, including $x$ and any endpoints. Enlarge the short collar radius once so that every $y\in S_x$ has $S_x$ in its collar ball. Use the enlarged collar counts in the zero-centered proof. For any exact hard bad-center component $B$ denote its whole collar by $\Gamma_B$. The bad centers have $|\phi_y|>r$. Distinct components have disjoint collars. Let $B_T$ bound both the block row and column sums of $T_N$ as in (9), so Schur's inequality gives $\|T_N\|_{2\to2}\le B_T$.

The actual chord satisfies $\|1-\exp(iu_e\cdot\sigma/2)\|^2=4\sin^2(|u_e|/4)\le |u_e|^2/4$. If $S_x$ is all good, the block row estimate gives $|(T_N\phi)_e|\le B_T r$ there. Hence for **arbitrary** thresholds

$$
 R_x^2>61 B_T^2r^2
$$

every active event has a bad center in $S_x$. The component of this center is unique and contains all of $S_x$ in its collar. For any distinct active cells assigned to the same component take their set to be $K$. Let $\phi_{\Gamma_B}$ agree with the integrated variables on that collar and vanish elsewhere. The relevant $T_N$ rows have unchanged values. The 244-edge sets are disjoint, so

$$
 \sum_{x\in K}R_x^2
 \le \frac14\sum_{x\in K}\sum_{e\in x}|(T_N\phi_{\Gamma_B})_e|^2
 \le\frac{B_T^2}{4}\sum_{y\in\Gamma_B}|\phi_y|^2.                 \tag{1}
$$

With $\alpha=1/(981504\pi^2)$ from the source proof take $\lambda=\alpha/(2B_T^2)$. The simultaneous factor $\exp(\lambda\sum_{x\in K}R_x^2)$ costs at most $\exp[(\alpha/8)\sum_{y\in\Gamma_B}|\phi_y|^2]$. The preintegration bound (13)–(17) of that proof retains a Gaussian $\exp[-(\alpha/2)\sum_{y\in\Gamma_B}|\phi_y|^2]$. After paying the cost, use $\alpha/4$ for the bad-center tails and $\alpha/8$ for the Gaussian integration. The new decorated elementary majorant is

$$
 e^{(H_N+K_N)|B|}
 [2e^2(4/\alpha)^{366}]^{|\Gamma_B|}
 e^{-\alpha r^2|B|/4}.                                            \tag{2}
$$

Indeed $(2\pi)^{-366}\int_{\mathbb R^{732}}e^{-\alpha|\phi|^2/8}\,d\phi=(4/\alpha)^{366}$. Relative to the published (17) the needed increase inside its radius formula (18) is $366 n_N\log2$. This cost grows polynomially in $N$. Its existing exponential whitening and long-tail controls thus still permit a finite $N$, then $r$, followed by a positive weak-coupling interval. This choice is independent of *all* $R_x$, the volume and the order of the insertions.

## All single-cell marks in one logarithm

Take any scalar insertions with $|f_x|\le\mathbf1_{E_x(R_x)}$ and true support in $S_x$. In the original integrand insert $\prod_x(1+z_x f_x)$. At a hard configuration assign a marked factor to its unique collar when its support meets a bad center. On every other support the factor is exactly one. These assignments are local to the elementary measures. Give each commuting mark the radius

$$
 T_x=e^{\lambda R_x^2}-1.
$$

The joint norm of the collar's new product at fixed integration variables is at most $\prod_{x}(1+T_x\mathbf1_{E_x})=\exp(\lambda\sum_{x\ {\rm active}}R_x^2)$ over that collar's assigned marks. Equations (1)–(2) pay its entire cost. The elementary sum, including the original weak family and the coarse responses, is at most $3b/8$. The two [tree estimates, (8)–(11)](../../stage40_followup_20261124/extraction/one_copy_connected_logarithm.md) give for the relative logarithm

$$
 \sup_y\sum_{P\ni y}e^{b|P|}
 \|(\log\Xi)_P\|_{\rm coarse;\,2,\,r_\eta;\,(T_x)}\le 3b/8 .
$$

The mixed coefficient for distinct selected cells is bounded by $(3b/8)e^{-b\ell}\prod_xT_x^{-1}$, where $\ell$ is their minimum connected cell span. Every mixed coefficient is unchanged by division by the unmarked partition. The external scalar and retained quadratic prefactors cancel in this coefficient. For thresholds with $\lambda R_x^2\ge\log2$, one has $T_x^{-1}\le2e^{-\lambda R_x^2}$.

## Disjoint multi-cell observables

Let the nonempty cell sets $A_1,\ldots,A_n$ be disjoint, with scalar tests satisfying $|f_i|\le\prod_{x\in A_i}\mathbf1_{E_x(R_x)}$. Choose a connected declared support $S_i$ including the true observable and forest supports and all $S_x$ for $x\in A_i$, also when $A_i$ itself is disconnected. Write $s_i=|S_i|$ and $M=\max_y\#\{i:y\in S_i\}$. Take mark radii

$$
 t_i=\frac{b}{8M}e^{-3bs_i}
       \exp\!\left(\lambda\sum_{x\in A_i}R_x^2\right).
$$

Expand $\prod_i(1+z_i f_i)$ in the exact elementary overlap grouping, using support $S_i$ for the selected label $i$. For any one component integral with a chosen set of such labels, the product vanishes unless every required event occurs. Otherwise every required cell $x$ has a bad center in $S_x\subset S_i$. Its collar and $S_i$ overlap inside this very graph component. Charge its $\lambda R_x^2$ to that collar. Each $x$ is charged once because the $A_i$ are disjoint and an exact weak label occurs at most once. Equation (1) holds for all charges to a collar together. Taking the supremum of the other weak factors and integrating the original decorated collar measures with this charge gives (2). Thus the component integral is bounded by the product of the enlarged elementary block majorants, the ordinary weak majorants, and a factor $be^{-3bs_i}/(8M)$ for each selected test. This is precisely the product majorant required *before* the rooted-tree counting. Duplicate labels permitted in that subsequent counting only enlarge the nonnegative bound.

The new rooted label cost is $b/8$, making the total at most $b/2$. With $\ell$ the minimum size of a connected set containing all $S_i$, coefficient extraction gives

$$
 \left\|[z_1\cdots z_n]\log\Xi\right\|_{\rm coarse;\,2,\,r_\eta}
 \le\frac b2\left(\frac{8M}{b}\right)^n
 \exp\!\left(3b\sum_i s_i-b\ell
               -\lambda\sum_i\sum_{x\in A_i}R_x^2\right).
$$

This is a fixed-real-event statement on the coupled first-step domain. The estimates hold at fixed radii on every coarse coordinate and physical source allowed by the original connected source algebra. They retain arbitrary fine gauge observables with their actual declared supports. Moving discontinuous events and the next interacting block require separate estimates.
