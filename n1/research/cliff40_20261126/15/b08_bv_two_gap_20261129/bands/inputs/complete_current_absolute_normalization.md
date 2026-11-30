# Explicit absolute normalization of the complete long-time current

28 November 2026, America/Los_Angeles. Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, `/root/temporal_mass`.
Task `cliff40-15`, Issue 149; original Wilson–Majorana B08.3.
Immutable input: `7e9f165bab5eae628409d158ba6c9ec9f38cc2ce`, PR 166.
Output: this bounded `temporal/` directory.

**Status:** quantitative corollary of the already proved complete-current
supplier. It improves the explicit absolute long-time lower bound. It
does not complete another acceptance leaf, determine a physical numerator
sign, or supply an admissible mass.

## 1. Original current and statement

Keep the original gauge and Majorana fields, complete physical trace,
all four spinor outputs, every current clover leaf, both coherent orders,
and the periodic gauge and antiperiodic fermion time conditions. Let
`T`, `T_(chi_a)`, `Z_N`, and `c_2(t)` retain their input meanings. The
index `a` remains the full original spinor index. On

\[
3\mid N,\qquad N\ge36,\qquad |m|\le1/2592,\qquad\beta\ge1,
\]

the complete-current short-time theorem [1] proves

\[
\begin{aligned}
\sum_a\|T_{\chi_a}\|_2^2
&\ge e^{-2000N^3}\beta^{-64N^3},\\
\sum_a\|T^{-1/2}T_{\chi_a}\|_2^2
&=\sum_a\|T_{\chi_a}T^{-1/2}\|_2^2
\le e^{200N^3}.
\end{aligned}
\tag{1}
\]

The inverse products in (1) are the closed Hilbert–Schmidt extensions
established in [1]. The exact physical trace identity [2] is

\[
N^3Z_Nc_2(t)=\sum_a
\|T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}\|_2^2.
\tag{2}
\]

Every original separated time for which (2) is the source dictionary
is covered below; in particular `t=N/3` and its neighbors `t-2,t+2`
are covered. The operator inequality itself holds throughout
`2 <= t <= N-2` without adding a physical contact-time assertion.

The result is

\[
\boxed{\begin{aligned}
N^3Z_Nc_2(t)
&\ge
\frac{\left[\displaystyle\sum_a\|T_{\chi_a}\|_2^2\right]^{N-3}}
{\left[\displaystyle\sum_a\|T^{-1/2}T_{\chi_a}\|_2^2\right]^{N-4}}\\
&\ge
\exp\!\left[-(2200N-6800)N^3\right]
\beta^{-64(N-3)N^3},\\[2pt]
c_2(t)
&\ge\frac{\exp\!\left[-(2240N-6800+6\log2)N^3\right]}
{N^3\beta^{64(N-3)N^3}}\\
&\ge\frac{\exp(-2240N^4)}{N^3\beta^{64N^4}}>0.
\end{aligned}}
\tag{3}
\]

The first inequality does not use a transfer-operator norm. In
particular, no equality between the physical and kinematic top
eigenvalues is needed. The original `Z_N` is retained in the first
two inequalities and bounded, rather than cancelled incorrectly,
in the last two.

## 2. Full bilateral spectral calculation

Use the existing positive transfer eigenvalues `lambda_r` and a complete
orthonormal basis of the original physical space. The coherent adjoint is

\[
T_{\chi_a}^{\dagger}
=(-C\gamma_0)_{ab}T_{\chi_b},\qquad
(-C\gamma_0)^{\dagger}(-C\gamma_0)=I_4.
\tag{4}
\]

Consequently

\[
\sum_a|\langle r|T_{\chi_a}|s\rangle|^2
=\sum_a|\langle s|T_{\chi_a}|r\rangle|^2.
\tag{5}
\]

All physical eigenvectors, degeneracies, zero energy differences, and
spinor entries remain in these sums. This uses a complete spectral
representation of the unchanged trace; it defines no selected spectral
source. Pairing the two original thermal orientations and applying the
arithmetic-geometric mean inequality gives

\[
\begin{aligned}
&\sum_{a,r,s}|\langle r|T_{\chi_a}|s\rangle|^2
\lambda_r^{t-2}\lambda_s^{N-t-2}\\
&=\frac12\sum_{a,r,s}|\langle r|T_{\chi_a}|s\rangle|^2
\left[\lambda_r^{t-2}\lambda_s^{N-t-2}
      +\lambda_s^{t-2}\lambda_r^{N-t-2}\right]\\
&\ge\sum_{a,r,s}|\langle r|T_{\chi_a}|s\rangle|^2
(\lambda_r\lambda_s)^{(N-4)/2}.
\end{aligned}
\tag{6}
\]

Normalize the nonnegative weights in this full sum by
`sum_a ||T_(chi_a)||_2^2`. The scalar function
`u -> u^(-(N-4))` is convex for positive `u`. Jensen's inequality at
`u=(lambda_r lambda_s)^(-1/2)` therefore gives

\[
\begin{aligned}
&\frac{\displaystyle\sum_{a,r,s}
 |\langle r|T_{\chi_a}|s\rangle|^2
 (\lambda_r\lambda_s)^{(N-4)/2}}
{\displaystyle\sum_a\|T_{\chi_a}\|_2^2}\\
&\quad\ge
\left[
\frac{\displaystyle\sum_{a,r,s}
 |\langle r|T_{\chi_a}|s\rangle|^2
 (\lambda_r\lambda_s)^{-1/2}}
{\displaystyle\sum_a\|T_{\chi_a}\|_2^2}
\right]^{-(N-4)}.
\end{aligned}
\tag{7}
\]

Full Cauchy–Schwarz and (1)–(5) bound its negative moment by

\[
\begin{aligned}
&\sum_{a,r,s}|\langle r|T_{\chi_a}|s\rangle|^2
\lambda_r^{-1/2}\lambda_s^{-1/2}\\
&\quad\le
\left[\sum_{a,r,s}|\langle r|T_{\chi_a}|s\rangle|^2
\lambda_r^{-1}\right]^{1/2}
\left[\sum_{a,r,s}|\langle r|T_{\chi_a}|s\rangle|^2
\lambda_s^{-1}\right]^{1/2}\\
&\quad=\sum_a\|T^{-1/2}T_{\chi_a}\|_2^2.
\end{aligned}
\tag{8}
\]

This finite first negative moment justifies Jensen on the complete
probability measure. Nonnegative summation justifies (6), and the
original source smoothing makes all displayed positive moments finite.
Equations (6)–(8) prove the first line of (3). Substitution of (1)
uses exactly

\[
2000(N-3)+200(N-4)=2200N-6800.
\tag{9}
\]

There is a useful normalization check. Rescaling the transfer by a
positive scalar and its two-step mark by the square of that scalar
rescales the left side of (3) by its `N`th power. The right side has
the same power because

\[
4(N-3)-3(N-4)=N.
\tag{10}
\]

Thus the inequality retains all original scalar factors in the
canonical transfer; an unrecorded vacuum-energy normalization is not
being used.

## 3. Bound the actual partition without changing its space

The canonical source theorem [1, equations (4) and (6)] uses

\[
T=(vF_m^{\rm can})^{1/2}K(vF_m^{\rm can})^{1/2},
\qquad 0<v\le1,\qquad
\|F_m^{\rm can}\|\le e^{40N^3}.
\tag{11}
\]

There are `6N^3` complex canonical modes. The original Wilson
convolution has diagonal kernel `K(U,U)=1`, and the full product Haar
measure has mass one. Positivity therefore gives

\[
\begin{aligned}
\operatorname{Tr}_{\rm kin}T
&=\int dU\,v(U)\operatorname{tr}_{\rm Fock}F_m^{\rm can}(U)
\le2^{6N^3}e^{40N^3},\\
\|T\|_{\rm kin}&\le e^{40N^3},\\
0<Z_N=\operatorname{Tr}_{\rm phys}T^N
&\le\|T\|_{\rm kin}^{N-1}\operatorname{Tr}_{\rm kin}T
\le2^{6N^3}e^{40N^4}.
\end{aligned}
\tag{12}
\]

The kinematic trace supplies an upper bound for the complete original
physical trace, using its invariant subspace. It does not replace the
physical partition. Dividing the positive lower bound (3) by the
upper bound (12) proves its final two lines. The last weakening uses
`6 log 2 < 6 < 6800`, `N-3 <= N`, and `beta >=1`.

## 4. Running family and unresolved temporal comparison

On the original fixed positive `K_0` family, at every cutoff where
`4 log N/K_0 >=1`, the last line of (3) is the explicit actual bound

\[
\boxed{
c_2(N/3;m_N,4\log N/K_0)
\ge
\frac{1}{N^3}
\exp\!\left\{-N^4
\left[2240+64\log\left(\frac{4\log N}{K_0}\right)\right]\right\}.
}
\tag{13}
\]

It is uniform over the entire original signed mass cap, including any
choice of the masses in that cap. It is also much weaker than the
signal-scale estimates needed for physical tuning.

In particular, the exact centered-source norm still contains

\[
\frac{c_2(t-2)+c_2(t+2)-2c_2(t)}{4c_2(t)}
=\frac{\displaystyle\sum_j b_j\sinh^2E_j
\cosh[(N/2-t)E_j]}
{\displaystyle\sum_j b_j\cosh[(N/2-t)E_j]},
\tag{14}
\]

with all inherited full-current transition coefficients `b_j` and
energies `E_j`. The new source-energy theorem controls a sum of the
two transfer energies. Equation (14) uses their difference, inside
`sinh^2`. Neither (3) nor that extensive first-moment estimate supplies
a cutoff-uniform bound for (14). A complete source commutator or
comparable relative estimate is still required.

The old normalization packet [3, section 5] already proved an absolute
long-current lower bound. Equation (3) gives substantially smaller
explicit constants using the independently improved one-sided inverse
supplier. This is a quantitative improvement within that same supplier.
Finite signal evaluation and its conditional termination were already
part of accepted conditioning; this corollary does not complete a new
precision or mass-existence obligation. No new construction credit is
claimed.

## Verification and exact dependencies

`verify_complete_current_absolute_normalization.py` checks the bilateral
inequality and its inverse-moment step on complete sixteen-state,
four-output auxiliary Fock columns obeying the original coherent
adjoint, including odd periods and all indicated thermal placements.
It also checks the exact exponent arithmetic and scalar covariance.
These are finite algebra checks; the all-volume theorem is (4)–(12).
No interacting gauge integral, formal proof-system certification,
physical endpoint sign, or actual mass tuning is asserted.

All paths below are at the immutable input above, under
`n1/research/cliff40_20261126/15/`:

1. `b08_complete_current_energy_20261128/integrated/complete_current_short_time_lower_bound.md`,
   equations (1), (2), (4), (6): complete physical source, inverse domains,
   canonical density, and kinematic norm bounds.
2. `b08_actual_signal_20261128/source_norm/actual_source_relative_boundary.md`,
   equations (1)–(4), and
   `b08_actual_admissibility_20261128/relative/sources/physical_current_discrete_wronskian.md`,
   equations (7)–(14): complete coherent adjoint, both thermal
   orientations, and original scalar normalization.
3. `b08_complete_current_20261128/normalization/actual_current_logarithmic_normalization.md`,
   section 5: previously established larger-constant long-time lower bound.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root/temporal_mass`.
