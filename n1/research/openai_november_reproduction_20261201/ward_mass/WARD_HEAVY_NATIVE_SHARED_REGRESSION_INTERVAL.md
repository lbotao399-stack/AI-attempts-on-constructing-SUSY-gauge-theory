# One joint folded uncertainty and why native branch balance is not a symmetry

Use the notation of the [signed-energy regression](WARD_HEAVY_NATIVE_SIGNED_ENERGY_REGRESSION.md) on the original heavy \(m=-1/2,\ \beta=4\log N\) AP measure. Put \(\Delta M=M_+-M_-\), \(a_s=x_s-h\), \(\ell_s=c_s-s\), and
\[
 L=M_+\kappa_+-M_-\kappa_-,\quad
 B=M_+M_-(x_+-x_-)(c_+-c_-),\quad
 D_0=2M_+(x_+-h)+\sum_s sM_s a_s\ell_s .
\]
Here \(L\) is one scalar signed regression remainder, not an independent error allowance in each row. The exact identities are
\[
 2P/(Z_N^2 U^2)=\Delta M L-B,\qquad
 2\widehat\delta/(Z_N^2 U^2)=D_0+L .
\]
The first is the exact branch decomposition. For the second, apply the covariance formula to \(F(1+C)=2F_++F(C-s)\) on branch \(s\). This makes the robust simultaneous sign test \(\Delta M L<B,\ L>-D_0\) on one interval of native \(L\). With \(\Delta M\le0\) both inequalities benefit from a larger \(L\); when positive, the inequalities constrain opposite ends. An empty intersection rules out simultaneous signs on the supplied data and relaxation. A measured interval of either original signed reading can additionally slice this same interval without adding a new source.

## Sharp endpoint-weighted interval in the folded Gram relaxation

Let \(y=sX\in(0,1)\) on branch \(s\), \(u_s=\mathbb E_s y=s x_s\) and let \(B_{s1}\) be the first \(y\)-moment of the wrong-source branch intensity in the same units as \(B_s\). Concretely \(B_{+1}=J^B_+/U,\ B_{-1}=J^E_-/U\). Put \(j_s=\mathbb E_s[y(C-s)]\). The positive two-source Gram for \((\chi,\mathrm{wrong})\), integrated on this branch against \(y\) and \(1-y\) with \(|F|\)-weight, gives
\[
 r_{s1}=2\sqrt{u_s B_{s1}/M_s},\qquad
 r_{s0}=2\sqrt{(1-u_s)(B_s-B_{s1})/M_s},
 \quad
 j_s\in[-r_{s1},r_{s1}]\cap[\ell_s-r_{s0},\ell_s+r_{s0}].
\]
Indeed \(C-s=\mp2\Re(\chi,\mathrm{wrong})/|\chi|^2\); Cauchy separately for the two weights bounds \(j_s\) and \(\ell_s-j_s\). Since \(\kappa_s=s(j_s-u_s\ell_s)\), add the two scaled branch intervals to give the interval of \(L=\sum_s M_s(j_s-u_s\ell_s)\). This keeps \(\ell_s=(I^E_s-I^B_s)/I^\chi_s-s\) at its measured value, rather than using an independent Cauchy radius for the mean and its covariance.

For these folded inputs alone, each interval is exact on the closed relaxation \(0\le y\le1\): assign a real positive two-by-two Gram atom with the corresponding diagonal masses and cross entry to each endpoint. Every point allowed by the displayed constraints has such atoms, since each cross entry satisfies precisely its Gram box; invert the linear \((\chi,\mathrm{wrong})\) transformation to recover \(E,B\). If both atom Grams are strict positive, moving them slightly inside and solving the two moment equations preserves positivity. Sharpness at boundary points is by approximation when the compatible strict interval is nonempty. Extra physical central moments, exact energies/phase relations, and common state constraints may shrink the interval; endpoint sharpness does not claim realization by Wilson states. In particular, a central full-current ratio cannot be held fixed arbitrarily when pushing a folded positive weighted atom toward zero energy. If only wrong zeroth moments are available, the exact known mean instead sharpens the simpler variance bound to \(|\kappa_s|\le \sqrt{\operatorname{Var}_s(X)[4B_s/M_s-\ell_s^2]}\), by centering \(C-s\) first.

## Original branch imbalance is genuine even in the heavy comparison

Coherent reversal in the physical two-arc representation changes the spin and the signed energy together. In the folded convention it returns the same folded label, not its opposite branch. Euclidean spin/spatial reflection does not implement an electric–magnetic duality of the massive Wilson source. A quantitative counterexample to identifying the two branch masses by AP coherence and the transfer Ward algebra is the original-clock, full Wilson–Maxwell heavy comparator of the [heavy Wilson–Maxwell comparator](../majorana_elimination/WARD_HEAVY_WILSON_MAXWELL_FINITE_CLOCK.md). There \(G=-\partial^c(p_++p_-)\), \(A=\partial^c(p_+-p_-)\), and \(A/U=-(M_+-M_-)\) directly on the folded transfer. Its common leading centered multipliers are \(-3/4\), but the leading central \(p_+\) weight is \(T+3\) and \(p_-\) weight is \(T\), where \(T\in[24.3979252502,24.3979252503]\) and the additive 3 is the physical electric spatial zero mode of that comparison. Therefore
\[
 A/G\ \longrightarrow\ -3/(2T+3)\ne0 .
\]
No omitted thermal arc or Wilson sign convention produces this mismatch. The free comparator does not rule out a separate dynamical identity of the interacting Haar measure; it rules out asserting branch balance from the known kinematic transfer/AP and physical clock inputs alone. The shifted shared interval above is designed to use unequal actual branches without weakening the source or suppressing the zero mode.

The original integral still needs the native integrated branch moment enclosures. This is a partial reduction, not a proof of B08.3.3 or a score change.

Independent exact check: 2,048 signed rational folded fixtures compared the two direct covariance readings with the common uncertainty formulas and checked the squared endpoint Gram bounds. The algebraic replay does not substitute for native moment measurements.
