# Stability of the four-row held-out certificate through a retained scale

Using the same physical units at both scales, write \(R(A,s)=\inf_x\|s+Ax\|_\infty\) with \(A=[c\ \tau]\) and the four rows of [the exact incompatibility distance](../majorana_elimination/FOUR_ROW_WARD_INCOMPATIBILITY.md). Let \(\mu=\inf_{\|x\|=1}\|Ax\|_\infty>0\), \(e_A=\|A'-A\|_{\to\infty}\), \(e_s=\|s'-s\|_\infty\). If \(e_A<\mu\), the pushed conditioning is at least \(\mu-e_A\), and
\[
R-e_s-\frac{2(\|s\|_\infty+e_s)e_A}{\mu-e_A}
\le R'\le R+e_s+\frac{2\|s\|_\infty e_A}{\mu}.
\]
Compare the objectives at their minimizers. Each minimizer is bounded in coefficient norm by twice its source norm divided by its conditioning since \(x=0\) is an eligible competitor. This uses full four-row conditioning, not invertibility of the chosen two calibration rows. For coefficient infinity-norm, \(\mu\) is the smallest result of the four one-variable linear programs with \(x_1\) or \(x_2\) fixed to \(\pm1\); any invertible row pair also gives \(\mu\ge1/\|A_{\rm pair}^{-1}\|_\infty\). This is an error estimate, not a refit of the physical held-out rows.

If the physically admissible coefficients are independently known to lie in a common bounded set \(K\), the constrained distance instead obeys the global estimate \(|R'_K-R_K|\le e_s+e_A\sup_K\|x\|\). One cannot infer uniform unrestricted continuity at full rank loss, as \(A_\epsilon=[e_1,\epsilon e_2]\) with \(s=e_2\) has zero distance for \(\epsilon\ne0\) and distance one at \(\epsilon=0\).

For same-history positive transfer alignments, changing an arc by \(d\) steps contributes the separate absolute bound \(\|T^{a+d}-T^a\|\le d/(a+1)\) for \(0\le T\le I\), integral \(a,d\ge1\). Telescope \(1-x^d\) and maximize \(x^a(1-x)\) on the spectral interval. In continuous physical time the marked estimate uses \(|\delta t|\|H e^{-\min(t,t')H}v\|\) for the actual endpoint \(v\). Apply to both arcs and each original shifted clock before transporting source rows. The generic bound is absolute \(O(N^{-1})\) for rounding on macroscopic arcs; it does not by itself pay the determinant-relative tolerance on the actual signed law.
