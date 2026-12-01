# A two-point Maxwell stress supplier for the even energy form

This is a conditional normalization supplier for the prelimit double-Ward
route, not a SYM theorem. The donor is November pure YM c1bb5a5566b2
(lean/YangMills/ShortDistance.lean, structure MaxwellLimit, field mixed):
compare marked same Ward stress entries with engineering factor r^4 on
each separated compact configuration, on one hierarchy and all small
radii. This is the donor comparison architecture only. For the **total**
canonically Ward-normalized SYM stress, the free comparator has a Maxwell
field and one adjoint Majorana field in each color, not the pure Maxwell
numeric normalization. Their connected free stress forms add, so a strictly
positive gauge two-photon contribution is a sufficient free witness; it
cannot cancel against the orthogonal fermionic sector. The mixed law includes j=0; no differentiated contact is needed
for the following inference. It must be reproduced at just the two
specified tests on the actual same-history SYM regulator; the pure
theorem is not carried across automatically.

Use the off-diagonal spatial T_12, with its declared identity subtraction,
supported after reflection by a compact strict positive-time smearing
f_r(x)=r^-4 f(x/r). The even native candidate is r^4 T_12(f_r).
The free Maxwell off-diagonal stress has positive nonzero two-photon
spectral measure. For example its vacuum-to-two-photon matrix element
is nonzero for opposite momenta on the third axis, with orthogonal
polarizations along axes 1 and 2: the two electric and magnetic
off-diagonal products have the same sign. This persists on small open
momentum neighborhoods and can be detected by a compact smearing
(e.g. nonnegative product smearing with spatial Fourier transform
nonzero about zero total momentum). Its strict positive-time support
gives finite free reflected norms and cross-correlations.

Choose a fixed dimensionless κ>0. Two applications of the donor-shaped
estimate, to the reflected diagonal and one time shift τ=κr, identify the
difference of the corresponding normalized SYM even Gram entries with
the positive total free quantity ∫(1−e^(-κE)) dμ_f(E), with μ_f the
sum of the gauge and Majorana connected spectral measures, up to an error tending
to zero as r→0. Each test uses separated compact support everywhere;
the identity subtraction carries through both pairings. Thus select
one sufficiently small physical r AFTER taking the common fixed-volume
cutoff and vacuum limits. On that single chosen even vector v,
⟨v,(1−e^(-τH))v⟩>0 proves nonzero spectral weight at H>0.
If needed apply same positive-time heat smoothing v₀=e^(-τ₀H)v
to obtain 0<⟨v₀,Hv₀⟩<∞; the positive spectral weight remains.
No finite-cutoff SUSY algebra is assumed and no odd overlap follows
unless the separate full double-Ward residual is controlled.

At present #53's signed plaquette/Casimir laws control equal-time or
microscopic units, not this physically normalized separated stress
difference on the SYM critical trajectory. No score claim.

## Frozen source and proof boundary

- November original commit:
  c1bb5a5566b2bad9d593980d470439f815895317.
  Public contract: [ShortDistance.lean, 80–108](https://github.com/yang-mills-group/OpenAI-YM-20261104/blob/c1bb5a5566b2bad9d593980d470439f815895317/lean/YangMills/ShortDistance.lean#L80-L108),
  Git blob 1ce37f69c0677d525d031f5b1242cdaec32ccb2e.
  The surrounding Existence contract has blob
  021fb2cd40c8f045fd6eff053f0f7b3a738e22ba, and the AllRadiiMaxwell
  implementation blob is 50cab946bc5aea429a46864fd3eddf049dd6193c.
- The fixed marked slot in the donor contract is literally
  (dimension 4, r^4 times T.stress 1 2), not an arbitrary new
  dimension-four frame vector chosen separately at each radius.
  The narrow port must preserve that canonical Ward-stress alignment.
  Set n=2, j=0, marked=(true,true), and choose both components 12.
  Smearing integrates the two disjoint compact configuration sets
  against a fixed finite-norm test after rescaling, so uniform absolute
  donor-shaped error remains o(1). The spatial shear has no identity
  mixing in a rotation-invariant limit; if the microscopic subtraction
  is needed it must be part of both entries from the outset.
- Free witness details: for momenta k=(0,0,k3) and p=(0,0,−k3)
  with k3>0 and respective polarizations e1,e2, their magnetic
  polarizations are e2,e1. The off-diagonal Maxwell stress has
  two-photon polarization factor proportional to
  E1(k)E2(p)+E2(k)E1(p)+B1(k)B2(p)+B2(k)B1(p), nonzero.
  A real nonnegative time smearing strictly above the cut has
  a strictly positive Laplace transform at 2|k3|, and the spatial
  Fourier factor is nonzero around k+p=0. Choosing one common color
  already gives positive spectral mass on an open two-photon set.
  Thus both the reflected free norm and its difference after any
  positive finite shift have the required strict signs.
- Ordering: first fix dimensionless κ and smearing. For each fixed
  r>0 obtain the same fixed-period/a→0 and subsequent vacuum-volume
  limiting pairings on the original candidate. Only then use r→0
  to select one sufficiently small but positive r and fix τ=κr.
  A later τ'→0 energy-form test uses that fixed vector (or its fixed
  heat smoothing) and does not require a diagonal r(a)→0 or a
  derivative in the radius. There is no ultraviolet stress transfer
  from equal-time contacts or a separate pure family onto SYM.
