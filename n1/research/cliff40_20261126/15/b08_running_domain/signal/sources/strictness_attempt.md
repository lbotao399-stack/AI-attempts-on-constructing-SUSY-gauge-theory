# Why the Wilson kinetic character decay has not yet excluded the Wronskian equality case

**Author:** ChatGPT, GPT-6 Astra Pro, `/root/b08_determinant_signal`.  
**Status:** a failed strictness route, separate from the proved Wronskian theorem. No additional theorem about the original current is claimed here.

## 1. The exact remaining operator identity

The positive pair formula in `physical_current_discrete_wronskian.md` shows that equality can occur only with zero absolute transition energy, or a single positive absolute transition energy and a saturated spinor cone. The zero-energy alternative implies

\[
[T,T_{\chi_\alpha}]=0
\]

for the complete original marked strip. The one-positive-energy alternative implies, for every original spinor position,

\[
\boxed{
T^2T_{\chi_\alpha}
-2\cosh(E)\,TT_{\chi_\alpha}T
+T_{\chi_\alpha}T^2=0.
}
\tag{1}
\]

Indeed each matrix element of its left side is

\[
(\lambda_r^2-2\cosh(E)\lambda_r\lambda_s+\lambda_s^2)
\langle r|T_{\chi_\alpha}|s\rangle,
\]

which vanishes exactly at \(\lambda_r/\lambda_s=e^{\pm E}\). The saturated cone also fixes the \(\gamma_0\) sign of each ordered transition. Equation (1) is weaker than that full saturation condition, so excluding (1) would suffice. No exclusion has been established here.

## 2. What the Wilson kinetic eigenvalues do prove

For one original SU(2) Wilson kinetic link at fixed \(\beta>0\), the character eigenvalues are

\[
\lambda_l=\frac{2e^{-\beta}I_{l+1}(\beta)}{\beta},
\qquad
I_n(\beta)=\sum_{k=0}^{\infty}
\frac{(\beta/2)^{n+2k}}{k!(n+k)!}.
\]

Comparison of each positive term gives the exact bound

\[
0<\frac{\lambda_{l+1}}{\lambda_l}
=\frac{I_{l+2}(\beta)}{I_{l+1}(\beta)}
\le\frac{\beta}{2(l+2)}.
\tag{2}
\]

Thus the adjacent *kinetic* angular energy gaps satisfy

\[
\log\lambda_l-\log\lambda_{l+1}
\ge\log\frac{2(l+2)}{\beta},
\tag{3}
\]

and are unbounded. For multiplication by the bare fundamental character, the exact product rule couples adjacent angular labels. This explains why a nonconstant bare spatial multiplication is a plausible source of infinitely many kinetic transition gaps.

But (2)–(3) concern the angular eigenbasis of the gauge convolution \(K\). They do not establish nonzero matrix elements of the complete physical \(T_\chi\) between interacting transfer eigenstates with two different energy differences. The already proved existence of high-energy states created by varying high harmonics is also not a statement about energy *differences of one fixed current*. Those implications are not used.

## 3. The bounded-log comparison has a representation restriction

At a fixed finite spatial volume and \(0<\kappa<1/6\), the matrix-valued multiplication \(vF_\kappa\) is strictly positive and bounded with bounded inverse. The valid order comparison is therefore for the kinetic-centered transfer:

\[
\inf_U\lambda_{\min}(v(U)F_\kappa(U))\,K
\ \le\ K^{1/2}(vF_\kappa)K^{1/2}
\ \le\ \sup_U\lambda_{\max}(v(U)F_\kappa(U))\,K.
\tag{4}
\]

The common positive canonical normalization multiplies both constants in (4). Monotonicity of the operator logarithm then bounds the difference between the kinetic-centered Hamiltonian and \(-\log K\) on their common form domain.

In contrast, (4) is not an order comparison for the spatially centered transfer \(M_gKM_g\) used in the proved source kernel. Its unitary equivalence with the kinetic-centered transfer transforms the source operator as well. A bare spatial clover multiplication cannot be moved across that equivalence without computing its actual transformed source dictionary.

Even in the kinetic-centered representation, a bounded difference of Hamiltonians controls its commutator with a *bounded actual source*. It does not automatically control the commutator with the original electric current. The complete marked strip is bounded because its two transfer steps smooth it. Removing those steps produces the original angular-generator term with its actual half-step placements and the spatial/coherent commutator terms. The domain, adjoint and source placements must all be retained before using an unbounded commutator argument.

## 4. The unresolved cancellation involves the full current

The pinned original-current formula contains, for a coherent annihilation row, the electric insertion

\[
\beta^{-1}\left(
2JT-\sum_{j\,\mathrm{colors}}c^j[D_i^j,T]
\right),
\qquad J=\sum_{j\,\mathrm{colors}}c^jD_i^j,
\]

and a distinct creation ordering. The magnetic term and every commutator term remain in the same original current. This is a complete source identity; \(J\) alone is not the current.

Consequently an argument that the bare magnetic multiplication has nonconstant kinetic energy differences would still leave two tasks:

1. Transport that statement to the actual physical current dictionary, with its complete coherent map and both electric half-clovers.
2. Rule out cancellation with the electric and commutator contributions in the full operator polynomial (1).

Neither task follows from kinetic character decay, a positive electric contact, high-energy states, or boundedness of the interaction relative to the kinetic Hamiltonian. They remain unproved in this attempt. The established Wronskian theorem therefore keeps its equality cases and does not claim a strict or trajectory-uniform lower bound.

## Source pins

The proved component's `source_registry.json` supplies the canonical transfer, source map, original current definition and B08 scope. `strictness_attempt_source_registry.json` separately pins the two additional sources used for the original electric-current placements and domains: commit `f9f766ed7f5649b8df767512e0050915d6aaf50a`, current blob `c2a84bc917f15cd111be9e6de3195f445fdcfe12`, and review blob `a9f846c6c9024805c4ebe89c2d0fe30ca42f233d`. These additions do not change the frozen theorem, verifier or certificate.
