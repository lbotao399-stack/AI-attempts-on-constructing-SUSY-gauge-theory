# A product-Haar probability upper bound for any native near-zero root

Geometry: N=6 periodic four-dimensional hypercube, 1296 sites, 5184 physical
oriented positive links, fundamental SU(2) with adjoint color, temporal
antiperiodic spin seam. The event is existential in the bare mass: at least
one zero of the native D_W(m) with Re m >= -1/2592, including complex m. This
is a product-Haar upper bound, not a proof about Wilson/Pfaffian reweighting.

If D_W(m) has a kernel, Re D_W(m)=W+Re m with
<psi,W psi>=(1/2) sum_edges ||psi_x-R_xy psi_y||², R in the adjoint with the
central AP seam sign included. W acts as identity on spin and has real
entries in color/site, so decomposing the normalized complex spin-color
vector into its real spin/color sections gives a nonzero real unit section
p with E(p)≤eta=1/2592. For f_x=||p_x||, reverse triangle gives scalar
half-Laplacian energy ≤E(p). The periodic scalar Laplacian has spectral
gap 1/2 and (on constants-orthogonal directions) Green diagonal
g=141200561/467026560 by exact Fourier sum, since cosines on sixth roots
are rational. Thus fbar² ≥(1-2eta)/1296 and
|f_x-fbar|≤sqrt(eta*g) by Cauchy-Schwarz in the Laplacian energy norm.
The checker compares exact squares to show each f_x ≥a=1/59.

Set n_x=p_x/f_x. For each edge the exact decomposition is
||f_x n_x-f_y R_xy n_y||²=(f_x-f_y)²+f_x f_y ||n_x-R_xy n_y||².
The sum of squared direction defects is therefore ≤2eta/a². Take a
maximal chord-delta-separated net on S², delta=59/15552; disjoint caps of
radius delta/2 have normalized area delta²/16. Each site direction is
within delta of a net direction; ≤16/delta² possible labels per site.
The change of the concatenated link-defect vector has norm ≤2delta*sqrt(5184).
Thus the root implies at least one net assignment with a squared
defect sum ≤q=(sqrt(2eta)/a+2delta*72)² (see receipt).

For a fixed net assignment (including the AP sign as needed), the adjoint
image on each independent fundamental Haar link is uniform on S². The
squared chord from the fixed other endpoint is Uniform[0,4]; all 5184
variables are independent for this fixed net assignment. The probability
of their sum ≤q is at most q^5184/(4^5184*5184!) by extending the cube
integral to the positive simplex. Union bound over all assignments,
no gauge quotient or double-count correction needed. The checker uses
integer comparisons to certify a final upper bound strictly below 10^-8773.
It replays on stdlib Python via `python3 -I -B check.py`.

Pfaffian zeros are a subset of determinant zeros; on the stated half-plane
the mass-normalization factor 4+m does not vanish. This bounds neither
signed numerator zeros nor the probability under an interacting Gibbs or
Pfaffian-weighted measure; in particular Haar factors cannot be reused
as independent in those laws. No new fields, numerical spectra, or GPU.
