# Independent numerical review of the limiting fine-clover susceptibility

Issues 85 and 149. Codex AI review for Li Botao at input `8005d7abee003fae60738465386679a97d93e301`. I checked the limiting-susceptibility section of proof blob `19b6d975326e6f29b44e3b7755d7c295a0da5c12` and replay blob `95c9f1ae75f4a505f58cfca20a6bec47343d9add`. [Proof](fine_clover_mean_map.md) · [Integer replay](check_fine_clover_covariance.py)

Each of the four leaves has weight $1/4$ in the Maxwell units $\sqrt\beta\,\operatorname{Im}U$. On axes 1 and 2 the four translates have Fourier multiplier $(1+e^{-ik_1})(1+e^{-ik_2})/4$, of squared modulus $c_1c_2$. The diagonal curl projection is the fraction of the squared difference-symbol norm carried by axes 1 and 2, hence $(2-c_1-c_2)/S$. Reflection through the root in an axis belonging to exactly one of two planes permutes the four leaves in each plane and reverses only that plane's orientation. Reflection invariance kills the mixed covariance. Permutations identify the diagonals. The common-root comparison is local, and the finite signed source covariance is a direct sum of identical site blocks by independent site gauge rotations. [Maxwell normalization](../wilson/signed_window/full_absolute_curvature_law.md)

For four-dimensional normalized torus measure, permutation symmetry gives the unmarked tail $p_K/2$. Reinstating $c_1c_2$ loses a nonnegative amount at most $\int(2-c_1-c_2)T^K\,dk=2(p_K-p_{K+1})$, since $1-c_1c_2\le2-c_1-c_2$ and the projection diagonal lies in $[0,1]$ away from its single undefined point.

I recomputed the moments using the one-axis exponential generating function $f(t)=e^{2t}I_0(2t)$ for $4c_i$, where $I_0$ is the modified Bessel function. Its differential equation $tf''=(4t-1)f'+2f$ recursively gives the derivatives at zero of $f^{4-m}(f')^m$ for $0\le m\le4$. The return, first marked and second marked sequences are the derivatives of $f^4$, $f^2(f')^2$ and $f^2 f'f''$, respectively. For the last sequence I used $2f^2 f'f''=(f^2(f')^2)'-2f(f')^3$. Exact integer comparisons matched both return and first-marked sequences through order 1025 and the second-marked sequence through order 1024. Summing all 1024 terms and using the tail bounds gave

$$
8558196892926743 < 10^{17}\kappa < 8558197496855605 .
$$

This encloses the common one-color variance of the original fine clovers at a single site.
