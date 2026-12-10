# R122: a sharper actual complex SU(2) polar price and enlarged numerical J cap

D06 Issue #300 / PR #303, original Wilson–Majorana, human owner Renko6626, native Dot root. Input f644b98f03e5349847554c022d3209b81f62e035, main 30547abd7e244914dc7db866fa854e93794b83bb; frozen criterion 496b64b7c802cf87e13431a8b22630ea45a352a2. Same calendar and strict negative subpole, original X/T and signed normalization. This refines the numerical constants of jsharp122, retaining its complete actual two-placement, smooth individual-chord gate and reconstruction argument. No Codex. **If the independently reviewed jsharp analytic proof holds, the change below raises its explicit cofinal literal-hard spend cap from 10^-9 to 7.5·10^-9, without changing the source, path or near-order cutoff.** A larger numerical cap is still far from the required ~0.0242, and no practical beta onset is supplied.

## 1. Actual complex quaternion projection

In the fundamental convention write the complexified SU(2) matrix as g=q_0 I+Σ q_i (-iσ_i), q_i complex. The four matrix basis elements are orthonormal for normalized Hilbert–Schmidt norm, so ||q(g)||_2=||g||_HS/√2<=||g||_op. For a real SU(2) matrix g0, q(g0) is a real unit quaternion. In the left polar decomposition g=p u with p positive Hermitian determinant one and u unitary SU(2), write p=cosh y I+i sinh y L for real unit anti-Hermitian traceless L. Multiplication of real quaternion matrices is real in this basis. Therefore

    Re q(g) = cosh y q(u),   cosh y>=1.

This identity is valid exactly, including y=0. Let r be the sum of complex parameter radii at a touched link after unitary conjugations to its real base g0. As in jsharp122, ||g-g0||_op<=exp(r)-1 and singular values lie between exp(-r) and exp(r) so |y|<=r. Hence

    ||cosh y q(u)-q(g0)|| <= exp(r)-1.

For 0<=r<=.03, exp(r)-1<=r/(1-r)<=3/97<1. Thus the real quaternion vectors on this ray and g0 have positive dot product, and if Δ is their geodesic angle in [0,π/2), the Euclidean distance from q(g0) to their ray is sin Δ, which is <=exp(r)-1. The elementary integral bound arcsin x<=x/sqrt(1-x²) and the previous rational estimate give

    Δ <= r / [(1-.03) sqrt(1-(3/97)^2)]
      = sqrt(50/47) r < 1.04 r.                             (1)

In particular theta(u) <= theta(g0)+1.04 r by the bi-invariant SU(2) triangle inequality, instead of the old 3r. This is a pointwise bound on the actual complex product before taking Cauchy; no holomorphic polar change of variables and no analytic change of Haar contour.

## 2. Magnetic and derivative price

With R121 individual real chord gate s<=.43, sum theta_e(g0)<=1.01 s. Use the same true R119 real relative-J ratio, Young (x+y)²<=1.02 x²+51 y² and incidence Σ_p(Σ r_e)^2<=16Σ r_e². In the actual complex tube max r_e<.03 the imaginary half ratios and electric kernels of jsharp122 remain paid by the ceiling 64 beta Σr_e²: the scalar magnetic log for each imaginary move is bounded by 8 exp(.12) beta Σr_e² <10 beta Σr_e², and the two half ratios and electric norm factor fit strictly within 64. For the nonmagnetic fixed Gaussian factors the original tube remains valid, e.g. 6*.13 exp(.06)<1 (also 6*.13 exp(.18)<1 even for a bounded threefold enlargement of the argument). Their linear total-radius exponent is unchanged. Thus the new quantitative actual norm cost is

    (beta/2)Σ_p(Σ_e theta_e(u))² + 64 beta Σ_e r_e²
       <= .91 beta s + 510 beta Σ_e r_e²,

since .5*51*16*(1.04)^2+64 <510. The raw coefficient price exp(8Σ_e D_e r_e), the universal genuine angular moment <39/beta, and compulsory real Bernstein factor 2 A_e are unchanged. No use of independence of physical links.

Use exactly the jsharp122 h-independent radii R_e=230 A_e/beta+beta^-2/3. Choose delta_p=3/400000000=7.5·10^-9. On Q_A=Σ A_e(A_e+B_e)<=delta_p beta(1+ell), with ell<=20 beta/9, eventually (1+ell)/beta<=2.23. The rational strict guard

    230² * 2.23 * delta_p < .03²

implies max R_e<.03 for all sufficiently large beta (the margin absorbs beta^-2/3). Thus all actual Cauchy circles for every order lie in the enlarged valid tube. The same summation with the true angular moment gives exp(o(1)(ell+1)) for the product of geometric factors, no 2^n substitute or generic derivative constant^n. Replace 3800 by 510 in the log-norm price, retaining that the exact leading quadratic is 510·230² Σ A_e²/beta+8·230 Q_A/beta. It is bounded above by (510·230²+8·230)delta_p (1+ell) < .21 (1+ell). Strict original raw length slack .7 exp(.25)<1 remains. The true original X far Fourier gate of R121 (Q_A small enough), original actual X midpoint shell, both J placements, disjoint-support designated-hop separated proof, signs, literal contacts and restored source are otherwise unchanged. Sup real ratio remains exp(o(beta²)); both the cutoff and order limits use the same hierarchy as jsharp122. Select the whole cheaper orientation, not a different orientation per edge. Isotype costs remain exp(o(ell)) as in R121.

This gives an explicit cap 7.5e-9 for the genuine complete literal hard subsource (or the symmetric min criterion). The raw unprojected complement is controlled with the exact same stripped original walks as temporal122. By its independently established 8 log(347/50) occupancy slope, no optional temporal jet needed, the full actual mixed V then satisfies

    H_V(u,W) <= poly(beta) [W³ + N^(-min(4.8,64 log(347/50) delta_p))].

The new fixed positive exponent is approximately 9.29905e-7, not remotely 3 and not a numerical error bound for accessible cutoff. This combines quantitative ingredients on the same original literal source, without adding the optional temporal saving or claiming a new threshold near the physical one. It does not deal with the fixed-W physical soft wall covariance, Ward/H3, mass trajectory or D10. No D06 completion, route, G or scientific score change.

Root finite exact certificates in Polar122.lean, verify_polar122.py. Independent AI review requested; no claim of formalizing complex polar analysis or native transfer as a whole.
