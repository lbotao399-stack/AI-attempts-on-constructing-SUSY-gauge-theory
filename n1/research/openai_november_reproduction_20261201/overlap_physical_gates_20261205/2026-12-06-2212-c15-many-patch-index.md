# C15: uniformly many admitted separated index-changing patches

Use the original fixed-width native all-good positive terminal Pfaffian law with (A_U=D_U+\tau P_U), uniform accretivity, Wilson–Haar (any additional collar must factor), and flat identity AP exterior. Let variable link patches be fixed-radius translates with disjoint plaquette and block supports. At fixed sufficiently large separation d, allow any K that fits the torus, including order ((N/d)^4). The variable-link domains can include disconnected topological components and the all-identity point. Product chart admission and Wilson action are exact because plaquette supports are disjoint. This is a pinned conditional law, never a comparison to the unrestricted law.

**Mixed oscillation with arbitrary surroundings.** Freeze the entire configuration except patch variables i and j, and compare their four original admitted endpoints. For Hermitian native Wilson matrices (H_{10}=H_{00}+V_i), (H_{01}=H_{00}+V_j), and (H_{11}=H_{00}+V_i+V_j), their imaginary-axis resolvents satisfy
$$
 R_{11}-R_{10}-R_{01}+R_{00}
 =R_{11}V_jR_{10}V_iR_{01}+R_{10}V_iR_{01}V_jR_{00}.
$$
The perturbations have bounded norm and rank at their anchors even when the change switches local topology. Uniform gapped resolvents have exponential off-diagonal bounds independent of all other patches. Each term has trace norm at most (C e^{-c d(i,j)}(g_W^2+y^2)^{-3/2}); integration yields mixed sign trace norm at most (C e^{-c d(i,j)}). Ordinary single-change differences of the overlap remain bilaterally exponentially anchored, and transported projector mixed differences are exactly zero. Bilinearly interpolate only the four *terminal matrices* (A_{ab}). All convex combinations stay accretive; the terminal kernels and their inverse have uniform exponential locality by weighted conjugation. Both first interpolation derivatives are bilaterally localized at their respective anchors. For (L(s,t)=\frac12\log|\det A(s,t)|),
$$
 \partial_s\partial_t L=\tfrac12\Re\operatorname{Tr}(A^{-1}\partial_s\partial_t A-A^{-1}\partial_s A A^{-1}\partial_t A),
$$
so both terms are (O(e^{-c d(i,j)})). The corner values differ from (logoperatorname{Pf}) only by a constant independent of U, since the real physical terminal orientation is strictly positive. Single-patch Haar and Wilson factors have zero mixed oscillation. This furnishes the uniform log-mixed bound without requiring the global product Radon ratio small.

**Exact local index and conditional rarity.** Compare the index increment caused by changing patch i with its increment in the isolated background. Telescope over removal of the other patches. Each integer mixed index difference is bounded by the corresponding mixed sign trace estimate (indeed each already vanishes at sufficiently large separation); alternatively the total is bounded by (C\sum_{j\ne i}e^{-c d(i,j)}<1). The lattice packing bound is (C' e^{-c' d}) uniformly in K and N. Hence the total native half-index is exactly (sum of the Q_i), where (Q_i) is the isolated half-index. Likewise the log-oscillation (sup minus inf in variable i) of the conditional body density relative to the true isolated law is bounded by (C' e^{-c'd}) after telescoping. On normalization this bounds their density ratio by (exp(\pm C'e^{-c'd})), independent of K. The previous isolated native action bound plus flat chart Laplace lower bound gives the true conditional rarity
$$
 \mathbb P(Q_i\ne0\mid U_{-i})\le C(1+\beta)^{3M/2}e^{-a\beta},
$$
and (|Q_i|\le C) since support size M is fixed.

**Variance without a global Radon bound.** The exact heat-bath on the whole patch i is allowed to jump between disconnected admitted components. Changing only patch j modifies its conditional kernel in total variation by at most (c_{ij}=C e^{-c d(i,j)}), via the log-oscillation bound and normalized density ratio. Both row and column sums of this symmetric majorant are at most (\(\alpha=C'e^{-c'd}<1\)). For completeness, couple rate-one patch updates with maximal conditional coupling. If two configurations differ on coordinates D, an update of i creates a disagreement with probability at most \(\sum_{j\in D,j\ne i}c_{ij}\), so expected Hamming distance contracts at rate \(1-\alpha\). This implies uniform exponential decay of centered bounded observables for fixed K (a harmless prefactor K). By reversibility and the spectral theorem applied to \(\langle f,P_t f\rangle\), the (L^2) spectral gap is at least \(1-\alpha\): a spectral component at any lower rate would violate that exponential bound; bounded f are dense. Thus
$$
 \operatorname{Var}_{\rm true}(Q)
 \le (1-\alpha)^{-1}\sum_i\mathbb E[\operatorname{Var}(Q\mid U_{-i})]
 \le C K (1+\beta)^{3M/2}e^{-a\beta}.
$$
This does not contradict reducibility of single-link local dynamics: our whole-patch heat-bath can replace the topology-bearing patch in one admitted jump. At the physical coupling (\beta=4\log N) the variance per patch has polynomial suppression, including K of mesoscopic or positive-density packing order, and the variance per physical lattice volume obeys the same upper bound times (K/N^4). No comparable conditional probability, susceptibility, or spectral gap is inferred on the unrestricted gauge law. No ambient C15 gate or rubric credit.


The same reversible patch Poincaré estimate gives Var(Σ_i f_i Q_i)≤C p_β Σ_i |f_i|². It also controls the actual full terminal mixed gauge reader m_x at sparse-chart level: changing patch i changes m_x by at most C exp(−c dist(x,i)), using both the literal local block projector change and the anchored terminal inverse resolvent. Hence Var(Σ_x f_x m_x)≤C Σ_i (Σ_x |f_x| exp(−c dist(x,i)))²≤C ||f||²₂ via geometric packing and the Schur test. The index variance bound is sharper for constant test; the second estimate carries no thermal β gain and is still only on the sparse chart.