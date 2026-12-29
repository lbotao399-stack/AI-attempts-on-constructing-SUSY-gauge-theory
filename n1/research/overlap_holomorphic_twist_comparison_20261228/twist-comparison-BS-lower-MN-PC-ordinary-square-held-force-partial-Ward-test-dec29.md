# Lower-vector independent ordinary square and held-force partial benchmarks (Dec29)

Research-only exact extension of the earlier scalar P calculation to its covariant derivative decomposition. The result is useful precisely because the **partial held common-scale sum is not a gauge-independent complete lower-source differential**. Do not fit the missing entries by formal LLC expectations. The actual high physical source/FE and original fixed normalization remain open.

## 1. Exact same source/target jet lists

In the earlier declared raw null directions n,m and relative Weyl jets x=X_+, y=X_-, u=D_n x, z=D_n y, v=D_m y, use literal ordered epsilon tensor with odd slots first. The derivative of b on the last slot carries the actual n,m intrinsic direction. The five inputs from the already peer-reviewed covariant identity are M1=ε(x,x,b_m)−ε(x,y,b_n), M2=ε(x,y,b_m)−ε(y,y,b_n), N1=ε(x,z,b)−ε(y,u,b), N2=ε(x,v,b)−ε(y,z,b), PC=ε(u,v,b)−ε(z,z,b). For M1,N1 use selected odd ordered color monitor A=(y^0,y^1,D_n² x^2); M2,N2 use B=(y^0,D_m y^1,D_n x^2); PC uses earlier scalar monitor (y^0,D_m y^1,D_n² x^2). These are exactly the relative derivative allocations of the previous formal lower-vector checker, not a projection onto unrelated uncontracted color components.

## 2. Independent responding-current mixed square

Use the same canonical two-mixed-line angular kernel as the prior P square, not the formal Q1 result. For each literal ordered spin pair choose responding slot, unvaried P-type spectator and emitted ordered colors; evaluate the two mixed responses with their actual intrinsic curvature/spin derivative allocations. The color+odd reordering contraction is −1 for every allowed term. Multiplicity of two identical labeled action vertices cancels 1/2! exactly as in the P square. The emitted normalized harmonic Taylor jets use the same null p and true compatible Weyl; every nonzero mixed derivative line has no log, asserted in the checker. For the lower M/N sources the total intrinsic source derivative order is1 rather than2 and the total selected output extra spin order is2 rather than3. Thus the two-line homogeneous shell degree is still −3, and the same sphere area, radial profile moment and raw-to-LLC factor −1/32 apply. No new field or coupling fit.

Exact stripped angular sums (including signed input coefficients and color) are M1 −32/3, M2 16, N1 −32/3, N2 32/3, PC 16/3. The same factor g²/(1024π²), equivalently divide by32 in g²/(32π²) units, gives

| selected monitor | responding square only | independent formal full Q1 |
|---|---:|---:|
| M1/A | −1/3 | 0 |
| M2/B | 1/2 | 1/2 |
| N1/A | −1/3 | −1/3 |
| N2/B | 1/3 | 1/6 |
| PC | 1/6 | 1/6 |

The fact three entries coincide is not evidence the other topologies individually vanish. In particular the two derivatives and moving shell/product root must be completed before using the total derivative identity on the actual charge; a single topology is not itself conserved.

## 3. Independent held common-total-scale extension and the explicit obstruction to interpreting it as a complete answer

Apply the same Gaussian radial common-total-Schwinger held spin-sequential plus clover and optional background gauge-fixing integration as in the previous scalar force calculation (Wilson force variation canceled by true nonlinear force identity, not added twice). Generalize the source polynomial contraction from the special P two-case formula to the literal ordered monomial list in §1. With hard spin momentum p and original curvature −k, for color d emitted from the hard response, e the held current, f the untouched spin, the term in common stripped normalization is minus the sum of the actual source coefficient times response[hard index, emitted index], D(p,hard intrinsic), D(−k,curvature intrinsic) over both responding slots with unchanged spin exactly the f monitor. The minus is the exact ordered color of the held kernel, same as for P. Distinguish color d,e from actual emitted derivative counts |α_d|,|α_e|, particularly in A where two colors share degree0. The two kernel denominators, Gaussian moments, common λ and endpoint normalization are unchanged. The generic algorithm independently reproduces the prior special scalar P exactly: UV=soft−1/9, finite GF1 1/72.

The five UV and soft residues in this direct calculation are respectively (4/3,−6,8/3,−2,−4/3). Independently the true local ordinary Weyl-residual upper chirality contact 8E10 and row0 responding kernel of the earlier covariant force note give (−4/3,+6,−8/3,+2,+4/3), using P-curvature momentum −k+ℓ and exact opposite color/relative factor2. These cancel both leading residues in every monitor, without using the formal lower Q1 expectation.

The finite parts of the **held partial reorganization** (the local contact just cancels its common λ^-1 residues as before) are:
| monitor | GF1 UV finite | GF1 positive finite | mass shift | GF1 combined | GF0 combined |
|---|---:|---:|---:|---:|---:|
| M1 | 3 | −14/3 | 2 | 1/3 | 2/3 |
| M2 | −7/2 | 43/4 | −9 | −7/4 | −5/2 |
| N1 | 28/9 | −37/9 | 8/3 | 5/3 | 2 |
| N2 | −19/6 | 53/12 | −2 | −3/4 | −7/6 |
| PC | −14/9 | 37/18 | −4/3 | −5/6 | −1 |

GF0 is the same chosen held convention without the optional background-gauge-fix arm. This is still an explicitly **partial** family of primitive/source groupings, not a genuine gauge-independent renormalized current action. Converting with the same raw spectator prefactor g²/(128π²) (divide by4 in g²/(32π²) units) and adding the square only yields for GF1 (−1/4,1/16,1/12,7/48,−1/24), GF0 (−1/6,−1/8,1/6,1/24,−1/12). The difference is real and nonzero in these auxiliary partial sums; the earlier P scalar cancellation does not extend to these lower monitors by blind transplantation. As a second warning, the lower total derivative combination −div M/12+div N/4+PC/2 of these partial answers is −1/96 (GF1) or −1/144 (GF0), whereas the separately computed P partial cancellation is zero. The exact covariant identity has its curvature commutator, all derivatives of the full current shell/source and physical lower receiver; neither a single topology nor this incomplete grouped prescription satisfies that identity automatically. The already explicit naive H0 longitudinal Ward defect at P and the genuine endpoint/relative EOM/proper source restoration are separate. This comparison is a diagnostic of **incomplete ordinary source completion**, not falsification of formal Q1, a new physical correction or a fitted counterterm. Do not infer any missing finite value by forcing the formal table.

## 4. Reproduction and scope

Three frozen exact checkers:
- check_twist_comparison_BS_lower_MN_PC_ordinary_square_mixed_loop_dec29.py, 5113 bytes, SHA256 ac704bc71b9488b041899ac06eb3232de32752234656687861d43ba45cfbf6ae. Author EXIT0, five exact angular tests, no log, ~4s.
- check_twist_comparison_BS_lower_MN_PC_ordinary_force_held_partial_dec29.py, 4724 bytes, SHA256 e4b35f24b8bdae707b889a33701810fb045a4eb99cd4ab4b0011ade6a4d23981. Run arguments 1 and 0; exact beta integrals and endpoint finite ledger; ~10–20s each depending machine.
- check_twist_comparison_BS_lower_MN_PC_ordinary_local_Weyl_residue_dec29.py, 2219 bytes, SHA256 9d1d00002d5678b8fbf2a270510a166d8cffb616023953239c07abcf691876b5. Author EXIT0, direct angular local residues, <1s.

All are ordinary finite auxiliary calculations, not actual selected overlap source evaluation. Next independently compute the genuine complete lower longitudinal and source/derivative companion, rather than treating this held partial as a prediction for the actual current. No physical qP, Q2, all-order or score change.
