# A macroscopic original SU(2) complement: one physical quiet temporal link

Actual AP N6 beta8, bare mass 0. Free and native source files pinned in
the tapes. Conditional on these frozen independent fields: p is the
original first-moment matched p node on color1; r is the original
middle radial node with equal inversion pair along color1; x is
original middle x radial node and first icosahedral direction; w
is true color3 Cayley 2.5e-7. All others are fixed to I. This does not
integrate p/r/x or w, and does not certify a nonzero mass interval.

The released physical coordinate is U0(0,0,0,1) (not a tree link or q).
The exact roster excludes its incidence on original B0, clover source,
marked plaquette, and any p/r/q/x neighboring Wilson faces. The native
fermion operator still reads it. Its six plaquettes have their other
links I at these specific anchors, and thus give exp[48(Re(Q)-1)];
this is not factorization under partially unfrozen neighbors.

For each r branch the true Dirac update has 40 columns, five disjoint
rank-eight updates including AP q with original seam sign. The
original source and true real Pf relative to the same P_free are
evaluated by directed interval elimination at 36 physical quiet
nodes per branch. At real SU(2) angles the rank-skew Pf and marked
cofactor degree in Q quaternion coordinates is at most four: two
SO3 minors from the two spin copies, with rotation minors linear
or constant in rotation entries. Since both source operators have
zero incidence, there is no extra Q factor. The original 12 exact
icosahedral S2 nodes eliminate odd terms and integrate degree<=5.
The residual polynomial in Re(Q) is integrated exactly by the
three positive Gauss nodes of the original exp48 Haar tilt.
The same projection works on chord .001 using the corresponding
truncated radial weight exp(-24e-6*u) sqrt(u)*sqrt(1-2.5e-7*u).

Positivity of the relative Pf branch at *all* Q, not just active
nodes: four-site restriction of unperturbed full AP G on the
two x/Q endpoints has row block-norm sum <.301 (<.31 guard).
Both x and Q full defects have disjoint supports and combined
op norm <=2; use Neumann on the compressed block, then global
Woodbury ||G||<=2+8/(1-2*.31). This leaves the remaining disjoint
small p/r/q defects of norm <.004002 safe, connected to original
free Pf. The bound deliberately uses triangle over Euclidean spin
basis matrices, not any fitted norm.

The complement is all physical Q outside chord .001. The receiver
recaps 144 genuine interval atoms from the two quadratures and
subtracts the cap raw numerator AND denominator after multiplying
each cap quantity by its actual Wilson mass ratio
8.9146296850716e-8. The supplement does not subtract normalized
ratios. True N_complement>1.1147519476764e-16 and
N_complement/D_complement>1.1383405587796e-16 before H/W_mark.
Same w physical repair >4900, so repaired ratio >5.5778e-13.
The complement carries >.99999991015088 of the same conditional
positive D. Individual angular node numerators have both signs
with magnitudes ~1e-13, so positivity here is genuinely due to the
original weighted angular integration, not a pointwise bound.

For a true further block computation, cache K0=I+R0*Gf*L0 and
G0=Gf-Gf*L0*K0^{-1}*R0*Gf for each p/r/x anchor and r branch. At each Q
use only 8x8 S=I+Rq*G0*Lq, multiply Pf by sqrt(det S), and evaluate
C*G0*B - C*G0*Lq*S^{-1}*Rq*G0*B. This is an exact Schur-complement
identity for this zero source-incidence link, not an approximation;
current receipts evaluate the complete 40x40 system. A second
link interacting in Wilson faces needs coupled angular/radial
weight rather than multiplying its one-link probability.

Replay on Mac native/:
  "$HOME/miniconda3/bin/python" -W error e07_kl_wide_x_macro_quiet_branch.py
  "$HOME/miniconda3/bin/python" -W error e07_kl_wide_x_macro_quiet_joint.py
  "$HOME/miniconda3/bin/python" -W error e07_kl_wide_x_macro_quiet_FULL_joint.py
  "$HOME/miniconda3/bin/python" -W error e07_kl_wide_x_macro_quiet_receiver.py
No Git or GPU. Not a total exterior or continuum sign.
