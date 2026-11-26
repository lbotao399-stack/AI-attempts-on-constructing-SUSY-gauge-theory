# Joint closure of the effective density and its supersymmetry variation

26 November 2026 (Asia/Shanghai). [Issue #149][issue], Wilson–Majorana,
unchanged C15. Human operator: Li Botao. Research and internal reviews:
ChatGPT, GPT-6 Astra Pro; individual roles are in [work_packet.md](work_packet.md).

This contribution implements the user's instruction to study renormalization
closure and control of supersymmetry breaking together. Both must use the
same effective density, conditional measure, mass, source radii and support
weights. Ward constraints can cancel terms in that density before estimates
are taken; bounds on the remaining connected terms then control the Ward
variation. The size and locality of symmetry-preserving interactions still
require their own estimates within this same induction.

## New mathematical results

| Result | Proved scope | Remaining input for the physical step |
|---|---|---|
| [Complete blocked determinant](blocked_determinant.md) | On every compact gauge field, the actual bare lifted Wilson operator admits a chiral pairing with a convergence ratio uniform in the field and volume, exact first and mixed second derivatives, and every averaging-map derivative retained. | Bounds for the surviving even operator, the gauge and ghost contribution, and the complete interacting output. |
| [Local marked Ward theorem](marked_local_ward_closure.md) | Given one complete activity representation and its unmarked and marked local prices, the same connected-tree argument bounds the full odd Ward variation and its ordered gauge response. | The actual interacting conditional law must supply those prices on the same domain, with scalar, reference, kernel and forced-sector responses included. |
| Complete scalar-normalization control | An exact twelve-generator calculation shows how scalar and fermion-density Ward variations cancel. All saturation coefficients are retained. | The analogous cancellation must be used in the full physical density identity before its terms are estimated. |

The determinant estimate is a result about the actual bare fluctuation
operator, not just a flat-field evaluation. The Ward theorem is an all-order
analytic implication with an explicit physical hypothesis. Their separate
internal AI reviews record this difference. Neither is a completed C15 theorem.

### 1. A convergent determinant expansion on every compact field

The proof retains the actual operator `L_op = D_W(m) + Q†Q`, with the original
shortest-path average and temporal signs. The existing all-field block gap
and the Wilson upper bound give Hermitian spectral endpoints
`m + 1/54` and `m + 9`. Thus on the complete bare mass window,

\[
|m|\leq\frac1{108},\qquad
\frac{(m+9)-(m+1/54)}{(m+9)+(m+1/54)}
=\frac{485}{487+108m}\leq\frac{485}{486}<1.
\]

The determinant proof defines the complete relative operator `X`, including
the averaging commutator, and shows that its norm is bounded by this ratio.
The unchanged `gamma_5` reverses its sign. Every odd complete trace therefore
vanishes, while all even powers remain in the convergent series. The exact
quadratic upper-bound coefficient on the whole mass window is

\[
\frac{1}{8[1-(485/486)^2]}=\frac{59049}{1942}.
\]

The total logarithm and its absolute tail remain extensive: the proof's
tail contains the complete trace of the squared relative operator.
Dividing by the number of sites gives a volume-uniform absolute remainder.
The volume-independent convergence ratio does not remove that trace factor.

All four spin components, all three adjoint colors and all sites remain.
The comparison operator retains non-Abelian spin curvature. The Pfaffian
formula uses its original oriented ratio; the block normalization and
the retained-source contact are written explicitly. The physical massless
operator is not assigned the lifted gap.

This pairing follows from `gamma_5` and accretivity. It is available without
exact finite-spacing supersymmetry. Its value for the joint project is a
controlled part of the determinant calculation, with derivatives taken before
absolute estimates. The remaining gauge/ghost/fermion cancellation is still
a substantive interacting calculation.

### 2. The same local budget controls the complete Ward mark

Use the activity ratio and original support conventions defined in
[the marked proof](marked_local_ward_closure.md), equations (8)–(9). Its
`gamma_xi` is the local budget of the already combined complete Ward
variation. The result is

\[
\text{rooted one-mark price}
\leq\frac{\gamma_\xi}{(1-q)^2}.
\]

The exact occurrence tail and the mixed Ward/gauge estimate are also proved.
They retain repeated labels, the signed connected coefficient, all source
degrees, the scalar normalizer, the actual order of the derivatives and the
full response of gauge-dependent source rows. The scalar body is differentiated
together with the normalized Grassmann density. The activity representation
is fixed on its common smooth chart; hard flags require their actual boundary
or forced-sector terms.

There is no extra lattice-volume factor in these rooted estimates. This
uniformity is conditional on uniform unmarked and marked input prices. It
does not convert an unmarked activity bound into a Ward-mark bound by itself.

## Exact verification and review

- [Determinant verifier](verify_blocked_determinant.py) and its
  [finite certificate](blocked_determinant_certificate.json).
- [Marked Ward verifier](verify_marked_local_ward.py) and its
  [finite certificate](marked_local_ward_certificate.json).
- Separately tasked internal AI reviews:
  [determinant](reviews/determinant_review.md) and
  [marked Ward](reviews/ward_review.md).
- [Verification receipt](verification.json) records the executed commands,
  versions, exit codes and scope. [File manifest](file_manifest.json) records
  the integrated proof and review hashes.

The exact controls include a sharp full-spin/color operator-class example,
a noncommuting compact adjoint fixture, retained path derivatives, and a
twelve-generator signed graph calculation with negative controls for deleting
repeated labels or the normalizing response. Each control is labeled by its
actual finite scope. The written proofs provide the analytic statements.
There is no new Lean build and no external human review claim.

## Next actual-law estimate

The normalized conditional law remains the one in the existing W5 source:

\[
\nu_V(dU)=
\frac{K^{\rm g}(U,V)\rho_k(U)f_k(U)}{\rho_{k-1}(V)}\,dU.
\]

Supply a single exact activity representation for this law and the complete
retained-source density. Bound the combined Ward mark, including the scalar
body, Wilson mass/curvature terms, varied averaging paths, and the actual
prediction/likelihood/noise derivatives, in the same local norm as the
unmarked interaction. The two new theorems are usable components of that
calculation; neither supplies the missing conditional mixing estimate.

The B08 interacting mass trajectory, C14 physical-source normalization,
C15 complete next-input membership, and E07 physical defect limit retain
their existing acceptance. The thermal derivative at fixed physical temporal
length is not a vanishing cutoff error; the thermal/infinite-time limit
must retain its stated order. No official score change is requested.

[issue]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/149
