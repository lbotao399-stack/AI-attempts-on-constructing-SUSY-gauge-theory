# Exact recentering of the current cut and the remaining relative factor

Human operator: Li Botao. Derivation: ChatGPT, GPT-6 Astra Pro, `/root/halo_geometry`, 2 December 2026. Distinct mathematical and source-placement review: ChatGPT, GPT-6 Astra Pro, `/root/halo_source_transport`, who checked the exact cyclic cross form, both arc normalizations, shifted-column energy coefficient, and complete positive-transfer diagnostic. The inherited original-current authorship and exact source bytes are recorded in `source_manifest.json`.

Use the complete positive transfer and complete source convention of `current_spatial_halo.md`. The notation \(Z(a,b)\) and \(\widehat T=T/\|T\|_{\rm kin}\) is inherited from `rg/WARD_AVERAGED_KINETIC_LOG_TAIL.md`, blob `90e425821649402aa1d0781194d25272613f0f62`, at commit `30ef9cafee079b2ccc0cee05feab63dc65b0faeb`:

\[
Z(a,b)=\sum_j\|\widehat T^{a/2}T_{\Phi_j}\widehat T^{b/2}\|_2^2,
\qquad a=t-2,\quad b=N-t-2,\quad t=N/3.
\tag{1}
\]

Here the dummy output index is written \(j\) only to distinguish it from the inherited arc-length argument \(a\). It still runs over all four original spinor outputs. No part of the source or state space is omitted.

## 1. A shift preserving the total propagation

Move a positive spatial multiplier \(F\) by an integer \(k\) inside the first thermal arc, with \(2|k|<a\). This is the actual ordered form

\[
\sum_j\operatorname{Tr}\left[
\widehat T^bT_{\Phi_j}^{\dagger}
\widehat T^{a/2+k}F\widehat T^{a/2-k}T_{\Phi_j}\right].
\tag{2}
\]

The multiplier need not commute with the transfer. Cyclicity gives (2) as the Hilbert--Schmidt cross form between the two complete columns

\[
\widehat T^{(a+2k)/2}T_{\Phi_j}\widehat T^{(b-2k)/2},
\qquad
\widehat T^{(a-2k)/2}T_{\Phi_j}\widehat T^{(b+2k)/2}.
\tag{3}
\]

Both columns have exactly the original total propagation \(a+b=N-4\). Cauchy--Schwarz in the positive multiplier form therefore gives the product of their own positive multiplier norms. Dividing by the original norm leaves the exact factor

\[
\boxed{
\frac{\sqrt{Z(a+2k,b-2k)\,Z(a-2k,b+2k)}}{Z(a,b)}.}
\tag{4}
\]

The common scalar normalization of the transfer cancels from (4). Removing a transfer step from the whole original norm is unnecessary. Cyclicity does not make (4) equal to one.

## 2. Every shifted column has its own uniform spatial moment

The complete inverse-source budgets in `negative_mass_source_plane_coercivity.md` apply unchanged to all exponents in (3). Its interpolation proof therefore bounds the sum of the two current-weighted logarithmic energies, in each column's own norm, by

\[
\frac{N-4}{N/3-2-2|k|}\,
N^3(2640+80\log\beta).
\tag{5}
\]

Apply the original potential inequality and divide by the \(3N^3\) spatial plaquettes, retaining translation and cubic covariance. Each shifted column has the per-plaquette bound

\[
\frac{
\frac{N-4}{N/3-2-2|k|}(2640+80\log\beta)
+\frac{39}{2}+6\log(m+7)+3\log1536+\frac92\log\beta}
{3\beta}.
\tag{6}
\]

For \(|k|\le N/12-1\), its first coefficient is at most six. Thus all of these individual spatial moments tend to zero uniformly on this collar at the prescribed coupling. The normalization in that statement is each column's own \(Z(a\pm2k,b\mp2k)\).

Equations (2)--(6) bound the original moved plaquette form by (6) multiplied by (4). The original transfer-energy theorem alone does not bound (4) uniformly in \(N\).

## 3. What the remaining factor measures

The complete joint left/right spectral weights of the source are nonnegative. Thus \(k\mapsto\log Z(a+2k,b-2k)\) is convex, and (4) is at least one. Its second derivative is four times the variance, in these complete current weights, of the difference between the left and right logarithmic transfer energies. A uniform upper estimate on (4) requires a bound on this excess-energy fluctuation or an equivalent source-specific comparison. The existing first moments of the sum of those energies do not supply it.

For an exact diagnostic of this logical gap, consider the positive complete two-energy source weights whose bivariate norm is

\[
Z(s,u)=e^{-(t-2)N^3}+e^{-sN^3}+e^{-uN^3}.
\tag{7}
\]

This is realized by a positive two-state transfer and a self-adjoint source. It is an auxiliary test of the hypotheses, not a replacement or restriction of the lattice model. Both inverse-source ratios are

\[
\frac{e^{-(t-2)N^3}+1+e^{N^3}}
{e^{-(t-2)N^3}+2}
\le e^{N^3}.
\tag{8}
\]

The unpropagated source norm lies between two and three. Both absolute inverse-source norms are at most \(3e^{N^3}\), and all logarithmic energies lie between zero and \(N^3\). These obey the numerical short-time, inverse-form, and logarithmic-energy budgets used by the current theorem. The norm is symmetric under exchange of its two arc arguments, so current adjunction and cyclic symmetry do not remove the example.

At the prescribed original arcs, for every positive admissible integer \(k\), equation (4) is at least

\[
\frac{e^{kN^3}}{3}.
\tag{9}
\]

To verify (9), divide the three norms in (4) by \(e^{-aN^3}\). The two numerator factors are

\[
1+e^{-2kN^3}+e^{-(b-a-2k)N^3},
\qquad
1+e^{2kN^3}+e^{-(b-a+2k)N^3},
\]

whose product is at least \(e^{2kN^3}\). The denominator is \(2+e^{-(b-a)N^3}\le3\). This proves (9) exactly.

The diagnostic excludes an inference of a uniform collar comparison from positivity, cyclicity, source adjunction, and the published inverse-source budgets alone. It does not exclude a further identity of the original local current that controls its excess-energy variance or bypasses (4).

## 4. Consequence for the full canonical connection

A gauge-dependent full Fock unitary multiplying the source inside its two-step block is not the same operator as a unitary multiplier at the positive reflected current cut. Formally moving it to that cut introduces its conjugation by \(\widehat T^{(t-2)/2}\) and the corresponding inverse power. That conjugate need not be bounded or unitary. The complete connection's pointwise Fock norm and spatial localization do not alone justify this move.

The direct spatial curvature and exponentially decaying multiplier estimates in `current_spatial_halo.md` therefore supply paid constituents at the existing cut. A source-specific transfer comparison remains necessary before applying them to the complete four-dimensional heavy-halo reconstruction. The interacting sign and scoring criterion remain unproved by these estimates.
