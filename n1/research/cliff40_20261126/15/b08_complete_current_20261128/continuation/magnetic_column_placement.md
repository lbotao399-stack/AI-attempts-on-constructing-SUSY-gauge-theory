# Exact placement of the original magnetic mark after the new normalization bound

28 November 2026. Human operator: Li Botao.
Author: ChatGPT GPT-6 Astra Pro, /root/physical_sign_4050.
Task cliff40-15, Issue 149. Original Wilson–Majorana B08.3.
Input commit a539cdbd386742764ec36ba1e963eb8bededdca7.

**Unscored continuation note.** This is an exact placement calculation
and a statement of the still missing inference. It supplies no new
completion, scientific check group, numerator sign or admissible mass.

Use the original potential-centered transfer
\[
T=(vF_m^{\rm can})^{1/2}K(vF_m^{\rm can})^{1/2},
\]
and the complete original spatially summed magnetic source. Its hat
is the original complete coherent map, including both creation and
annihilation orders:
\[
\widehat{\chi^B_a}
=(F_m^{\rm can})^{-1/2}
F_m^{\rm can}\!\left[\sum_x\chi^B_a(x)\right]
(F_m^{\rm can})^{-1/2}.
\]

All original clover leaves, sites, colors and four spinor outputs
remain. The exact two-step mark satisfies
\[
\begin{aligned}
T_{\chi^B_a}
&=(vF_m^{\rm can})^{1/2}K\,
vF_m^{\rm can}\!\left[\sum_x\chi^B_a(x)\right]
K(vF_m^{\rm can})^{1/2}\\
&=T\,\widehat{\chi^B_a}\,T.
\end{aligned}
\tag{1}
\]

Therefore its complete padded column at the original separation is
\[
\boxed{
T^{(t-4)/2}(TT_{\chi^B_a}T)T^{(N-t-4)/2}
=T^{t/2}\widehat{\chi^B_a}T^{(N-t)/2}.
}
\tag{2}
\]

The complete four-step centered-difference mark and its column are
\[
\frac12(T^2T_{\chi^B_a}-T_{\chi^B_a}T^2)
\]
and
\[
\boxed{\begin{aligned}
&\frac12T^{(t-4)/2}
(T^2T_{\chi^B_a}-T_{\chi^B_a}T^2)
T^{(N-t-4)/2}\\
&=\frac12\left[
T^{(t+2)/2}\widehat{\chi^B_a}T^{(N-t-2)/2}
-T^{(t-2)/2}\widehat{\chi^B_a}T^{(N-t+2)/2}
\right].
\end{aligned}}
\tag{3}
\]

These are complete operator identities. They do not commute a
magnetic source through a transfer factor.

The new normalized plaquette estimate instead bounds
\[
\frac{
\sum_a\left\|
(1-\tfrac12\operatorname{tr}U_p)^{1/2}
T^{(t-2)/2}T_{\chi_a}T^{(N-t-2)/2}
\right\|_2^2
}{
N^3Z_Nc_2(t)
}
\le
\frac{2^{45}}{3\beta}[1+\log(1+\beta)].
\tag{4}
\]
It is multiplication at the displayed ordinary cut of the already
propagated complete-current column. Equations (2) and (3) are
different complete columns. Equation (4) has not been shown to bound
their norm relative to that same actual denominator.

Moving an original scalar multiplier \(f\) through \(k\) ordinary
transfer factors, for a positive integer \(k\), gives exactly
\[
\boxed{
[f,T^k]=\sum_{j=0}^{k-1}
T^j[f,T]T^{k-1-j}.
}
\tag{5}
\]
Every placement remains. The currently proved one-link kinetic
estimate concerns its stated complete current column. It supplies
no bound on the entire sum of differently placed marked columns
in (5). Even a triangle estimate using a uniform error of the
available order would retain its \(k\)-dependence; no vanishing
bound for that full sum has been proved.

Likewise the accepted commutator anchor
\[
\left(\sum_a\|K^{1/4096}J_aK^{1/4096}\|_2^2\right)^{1/2}
\ge e^{-512N^3[1+\log(1+\beta)]}
\]
is a lower bound for a complete Hilbert–Schmidt norm. It is not
an operator lower bound that permits division by the current or
factorization of every other source as a bounded multiplier of it.

The original sufficient comparison remains
\[
-\partial_0^c\langle\chi^B,\chi^B\rangle_t
\le
-\partial_0^c\langle\chi^E,\chi^E\rangle_t.
\tag{6}
\]
No implication from (4) to (6), or to the nonvanishing of the original
electric response at a Ward numerator zero, is claimed here.
All physical tuning, the actual numerator signs and the required
\(N\mathfrak m_N\to0\) conclusion retain their original scope.

Sources: the pinned complete source map and original two-step marks
in b08_actual_admissibility_20261128/relative/sources/;
actual_source_relative_boundary.md equations (3), (4), (22);
the distinctly reviewed new
actual_current_logarithmic_normalization.md equation (23).
No auxiliary physical model is introduced.
