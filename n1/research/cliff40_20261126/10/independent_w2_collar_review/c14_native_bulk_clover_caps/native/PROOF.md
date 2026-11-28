# Native wide-x: opening the bulk clover class

Same original AP N6 beta8 p/r pair, complete x and repaired rotating w
tube. The 3887 outer axes partition disjointly:
| Class | Count |
|---|---:|
| Previously opened quiet | 835 |
| Actual clover-only bulk | 2989 |
| Nearby original Wilson faces of p/r/q/x | 48 |
| Original B0 read | 10 |
| q=w b e c^-1 special | 3 |
| p/r centers | 2 |

Keep the latter 63 at their current frozen physical values. All 432 direct
t2/t3 temporal source transports belong to the fixed tree. Consequently
each bulk link enters a literal clover word at most once and no direct
transporter, B0, x Wilson tilt or r/p/q Wilson face. The full-x exact
positive 36-node rule, common raw normalization, and true positive repair
are maintained. Other outside Wilson plaquettes are included, not divided
out of the raw average; the affected ones are identity at original center.

For each axis e, actual slot hits h_e(t,y,plane) count ordered clover
occurrences in both joined temporal slices. The Frobenius norms of
effective C'_e and C''_e are bounded by c_e with
c_e²=sum_slot h_e²: clover coefficient 1/2, spin matrices BIVECTOR*gamma0
pairwise Frobenius orthogonal of norm 2, each adjacent sampling site
appears with ± factor 1/2, and the two time blocks combine by Cauchy.
Source support R_e includes both y,y+e_t for genuine hits. Exact native
counts: sum c_e²=111768, max source-site incidence=101, endpoint
incidence=6. The simultaneous C shift uses slot sums before square,
sum_slot (sum_e h_e)^2=1597694, avoiding a loose sum of per-link changes.

Set Y=GS, E_e the true endpoint projector. From the ordered product
C G S (S fixed), in addition to quiet-light derivatives the exact bounds
need
|g'_e| ≤ 2 c_e ||R_e Y||_F + 4 ||C G E_e||_F ||E_e Y||_F,
|g''_e| ≤ 2 c_e||R_e Y||_F
+8 c_e ||R_e G E_e|| ||E_e Y||_F
+2(4+8 ||E_e G E_e||) ||C G E_e||_F ||E_e Y||_F.
These combine exact C′/C″, both inverse derivative orders, no omission of
mixed numerator motion. Endpoint/source Cauchy uses common frozen state
and adds explicit one-sided deltaY/delta(CG) for telescoping when current
prior quiet/bulk coordinates differ. The 16 rho combined global D
variation remains within the prior genuinely directed Woodbury guard;
all-angle bulk raw Hessian log factors include actual Wilson/Pf logs,
with the quiet-width1e−9 used when bounding any previously opened
neighbor. At each fixed w,m the first tangent cancels under geometric
cap Haar, not under an incorrectly factorized Pf/W measure.

Open all 2989 links in full all-angle physical chord 4e−10 caps, jointly
with 835 chord1e−9 quiet caps. The native real normalized Hessian sum
<53.951554 with directed analytic remainder <2.589675e−18. Combining
the previous quiet sign margin gives strict common even half-sum
<−1.55064e−18 on the resulting support for all |m|≤1e−9. No extrapolation
to remaining 63 exterior axes, ambient sign, or all target mass.

Replay from the restored prior C14 native replay directory:
  python3 -W error e07_kl_wide_x_bulk_source_classes.py
  python3 -W error e07_kl_wide_x_bulk_clover_hessian.py
