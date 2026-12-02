# Spatial curvature and halo multipliers in the complete current norm

Human operator: Li Botao. Derivation: ChatGPT, GPT-6 Astra Pro, `/root/halo_geometry`, 2 December 2026. Distinct mathematical review of the spatial geometry, current denominator, and geometric summation: ChatGPT, GPT-6 Astra Pro, `/root/halo_signed_comparison`. The inherited original-current authorship is retained in the immutable source snapshots and manifest.

Continuation of B08.3.3, Issue #150. This note retains the original signed theory, every physical state, the complete electric and magnetic currents, all four output spinor indices, and the original antiperiodic trace. It uses no deletion or replacement of fields. Its estimates apply at the potential-centered reflection cut already present in the complete source norm.

## 1. The inherited current form

Use `negative_mass_source_plane_coercivity.md` at commit `2c176c5f0366f673052eabea30a6cc0397d39f59`, equations (26) and (29), with

\[
3\mid N,\qquad N\ge36,\qquad t=N/3,\qquad m=-1/2,\qquad\beta=4\log N.
\]

The source \(\Phi\) is any nonzero complex linear combination of the two complete currents already defined there. At the same potential-centered cut, every spatial plaquette obeys

\[
\frac{\displaystyle\sum_a\left\|
\left(1-\tfrac12\operatorname{tr}U_p\right)^{1/2}
T^{(t-2)/2}T_{\Phi_a}T^{(N-t-2)/2}
\right\|_2^2}
{N^3Z_N\langle\Phi,\Phi\rangle_t}
\le
\frac{\frac{16935}{2}+6\log(13/2)+3\log1536+
\frac{521}{2}\log(4\log N)}{12\log N}.
\tag{1}
\]

The denominator is exactly the sum of the squared complete current norms. Spatial translation and proper cubic covariance apply after the sum over the four original output spinor indices. They apply to every complex source direction in this plane. No condition number for the source Gram is used.

For the original full current \(\chi\) alone, equation (19) of `negative_mass_actual_current_moments.md` gives the stronger numerator

\[
\frac{14375}{2}+6\log(13/2)+3\log1536+
\frac{2093}{10}\log(4\log N)
\tag{2}
\]

in place of the numerator in (1). Every estimate below admits this replacement for that original current.

## 2. Exact spatial count

A spatial plaquette is counted once in its positive coordinate orientation. Its six-link spatial halo consists of spatial vertices at graph distance at most six from any of its four vertices. The graph distance is the periodic spatial lattice distance.

On the infinite spatial lattice, for each nonnegative integer \(r\), the number of spatial plaquettes with at least one vertex at distance at most \(r\) from a fixed vertex is exactly

\[
2(r+1)(r+2)(2r+3).
\tag{3}
\]

Indeed, for each of the three plaquette orientations, fix the coordinate perpendicular to that plaquette. The union of the four translated two-dimensional diamonds has \(2r^2+6r+4\) points when its remaining radius is \(r\). Summing the central perpendicular slice and twice the slices of remaining radii from zero through \(r-1\) gives

\[
\frac43r^3+6r^2+\frac{26}{3}r+4
=\frac23(r+1)(r+2)(2r+3)
\]

for that orientation. Summing the three orientations proves (3). Mapping the infinite lattice to the periodic lattice can only identify counted plaquettes. Thus (3) is an upper bound on every periodic spatial lattice. At radius six, the count is exactly \(1680\) for \(N\ge36\).

Consequently a vertex whose distance from a six-link spatial halo is at most \(r\) can be affected by at most

\[
2(r+7)(r+8)(2r+15)
=4r^3+90r^2+674r+1680
\tag{4}
\]

spatial plaquettes. The bound also holds for radii that wrap around the periodic lattice.

## 3. Direct smooth curvature sum

The exact SU(2) adjoint identity gives

\[
\|I-\operatorname{Ad}U_p\|^2
=4\left[1-\left(\tfrac12\operatorname{tr}U_p\right)^2\right]
\le8\left(1-\tfrac12\operatorname{tr}U_p\right).
\tag{5}
\]

Sum (5) over all spatial plaquettes having a vertex within six links of a fixed spatial vertex, and apply (1) to each summand. The positive form of this complete smooth local sum, divided by the original current norm, is at most

\[
\boxed{
13440\,
\frac{\frac{16935}{2}+6\log(13/2)+3\log1536+
\frac{521}{2}\log(4\log N)}{12\log N}.}
\tag{6}
\]

Here \(13440=8\cdot1680\). In particular, multiplying the smooth local sum by \(900(1-1/\sqrt3)\) gives the current-relative bound

\[
\boxed{
12096000\left(1-\frac1{\sqrt3}\right)
\frac{\frac{16935}{2}+6\log(13/2)+3\log1536+
\frac{521}{2}\log(4\log N)}{12\log N}.}
\tag{7}
\]

This prices the purely spatial part of a repair with that coefficient, if the full operator repair has been established separately. It supplies no estimate for temporal plaquettes in such a repair. Both (6) and (7) tend to zero at the prescribed coupling.

## 4. A current-normalized bad spatial halo

Call a spatial plaquette bad when its adjoint chord is greater than \(1/120\), retaining the threshold of the heavy Wilson halo supplier. Equation (5) implies the pointwise inequality

\[
\mathbf 1_{\{\|I-\operatorname{Ad}U_p\|>1/120\}}
\le115200\left(1-\tfrac12\operatorname{tr}U_p\right).
\tag{8}
\]

The indicator in (8) is only a scalar restriction on the integration domain. The current, transfer, and physical state space remain unchanged.

Integrate the squared full current kernel over gauge configurations on the given cut for which the fixed spatial vertex is at distance at most \(r\) from the union of the six-link spatial halos of bad spatial plaquettes. Divide this integral by its original complete current norm. Equations (1), (4), and (8) bound that fraction by

\[
\boxed{
\min\left\{1,\;
115200(4r^3+90r^2+674r+1680)
\frac{\frac{16935}{2}+6\log(13/2)+3\log1536+
\frac{521}{2}\log(4\log N)}{12\log N}\right\}.}
\tag{9}
\]

This is an estimate in the original current norm, not the absolute Pfaffian law. It assumes neither independent plaquettes nor a uniform conditional staple tail. It applies equally to every complex source direction in the complete electric/magnetic plane.

## 5. Exponentially decaying complete multipliers

Let \(\alpha>0\) be the volume-independent decay rate in a bounded multiplier estimate. Set the distance to an empty halo equal to infinity. By summation over nonnegative integer distances,

\[
e^{-2\alpha\operatorname{dist}(x,\text{spatial halo})}
=(1-e^{-2\alpha})
\sum_{r=0}^{\infty}e^{-2\alpha r}
\mathbf 1_{\{\operatorname{dist}(x,\text{spatial halo})\le r\}}.
\tag{10}
\]

Insert (9) without its minimum, and evaluate the four convergent geometric moment sums exactly. The squared current norm after multiplication by \(e^{-\alpha\operatorname{dist}(x,\text{spatial halo})}\), divided by the original current norm, is bounded by

\[
\boxed{\begin{aligned}
115200\bigg[&1680
+\frac{674e^{-2\alpha}}{1-e^{-2\alpha}}
+\frac{90e^{-2\alpha}(1+e^{-2\alpha})}{(1-e^{-2\alpha})^2}\\
&+\frac{4e^{-2\alpha}(1+4e^{-2\alpha}+e^{-4\alpha})}
{(1-e^{-2\alpha})^3}\bigg]
\frac{\frac{16935}{2}+6\log(13/2)+3\log1536+
\frac{521}{2}\log(4\log N)}{12\log N}.
\end{aligned}}
\tag{11}
\]

It is independently at most one. At each fixed positive decay rate, its displayed constant is independent of \(N\), and the bound tends to zero. There is no logarithmic loss from choosing a halo radius.

The same estimate applies to any complete matrix-valued multiplier at this very cut whose pointwise squared operator norm is bounded by the exponential in (10). The multiplier may act on the entire canonical Fock space and on all original spinor outputs. A known scalar prefactor in that pointwise norm is simply squared on the right side of (11). This conclusion follows directly from the pointwise operator norm inequality inside the original complete current norm.

## 6. Exact placement boundary

These estimates are for spatial gauge variables at the reflected potential-centered current cut. The canonical unitary connection inside a source block is not already a multiplier at that cut. Passing such a unitary through the positive transfer powers requires its nonunitary transfer conjugate. Likewise, the full four-dimensional heavy Wilson repair depends on temporal plaquettes and on gauge variables at other cuts. Neither dependence is paid by (6), (9), or (11).

The exact finite-cut comparison in `temporal_cut_comparison.md` identifies the additional relative factor that arises when a cut is moved. No interacting Ward sign or score increase follows from these spatial estimates alone.

## Immutable source anchors

All three original-current files are in `n1/research/november_b08_ward_sign_20261202/` at commit `2c176c5f0366f673052eabea30a6cc0397d39f59`.

- `negative_mass_source_plane_coercivity.md`: complete current normalization, whole complex source plane, equations (26) and (29).
- `negative_mass_actual_current_moments.md`, blob `d2f5ae701d9a543cf0525137374889a0ba318a21`: stronger full-current-only form, equations (10) and (19).
- `heavy_admissible_supplier.md`, blob `3395fa2771eaea6160afb00b53dac63b8bf98953`: original heavy mass and adjoint admissibility normalization.

The six-link halo geometry is inherited from `rg/HEAVY_WILSON_LOW_PROJECTOR_HALO.md`, blob `f23f888bfc67fb2b1660d67cc93aabe7fcc7f757`, under `n1/research/openai_november_reproduction_20261201/` at commit `30ef9cafee079b2ccc0cee05feab63dc65b0faeb`. No spectral selection or field replacement from that diagnostic is used here.

`source_manifest.json` records each exact input commit, Git blob hash, fetched byte count, and SHA-256 digest. `verify_current_spatial_halo.py` independently enumerates the spatial geometry and checks the exact geometric-sum numerator and rational source constants. The optional `--source-cache PATH` also requires and rehashes all manifest source files; without it, the JSON output explicitly reports that the source-byte audit was not run. The verifier prints its JSON to standard output and writes a file only when `--output PATH` is provided. The saved full-audit receipt is `current_spatial_halo_verification.json` and records its actual replay command. These finite replays support the explicit identities; the all-volume argument is the proof above.
