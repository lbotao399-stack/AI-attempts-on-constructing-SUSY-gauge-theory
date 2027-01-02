# Literal measured E' mesh-to-short-moment bound and wave fit

This binds the actual signed prepared kernel of the final complete E' support roster to Wave (1),(2),(5),(6), with numerical constants. It uses the actual output cumulative band P_M, the original selected wave, actual previous/next thresholds and anchored E norm. It does not assert the still missing physical integrated E' estimates (5).

Sources: original overlap_occupied_wave_dec24.md blob 98e52052436fd601bd05b5449c38bdfced0c89c0, original overlap_occupied_reset_dec24.md blob 24c9d1a2838b102f244d857bf10b0a29ab61f043, ActualOldPreparedShortTwoOpenLift432 blob 42118b6be5fc97c151342bc51baab8c81d711e6a, ActualOldNativeShortWaveStencilMoment432 blob 0284bb0c8e9aebe37b20a81d36215f71d186d312. Current actual E anchor and prepared receiver are ActualHistoricalEAnchorWeightedRootJan02, ActualHistoricalPreparedShortEJan02, ActualHistoricalPreparedShortEWeightedMassJan02 and ACTUAL-HISTORICAL-PREPARED-E-WEIGHTED-FLAT-ALIGNMENT at 753e59c54bd927cb09ec9cff1eff884de48088b2.

## 1. Exact measured split, no hidden inverse mesh factor

Use the whole finite actual regular log E', once per grouped physical E label e (after signed coefficient grouping, not positive expansion copies). For its chosen stored coefficient anchor o, complete support cover n(e) and slot pair I, let p(e,I) be the absolute grouped physical exterior coefficient, with h^2 and position weight (1+d_o(I))^2 as in Components (119.5). Let alpha_A denote the true measured E norm at exponent A>0. Each anchor sum is <=alpha_A, not each hit sum. No K label enters this flat regular kernel.

Prepare the signed opposite-charge row of the true pair using the actual prepared two-lift rule, including equal tie fractions and actual AP phase, then average exactly once over first site. Let k_< and k_>= be the resulting short and long coefficient kernels, separated by n(e)<m_L using FINAL complete support. On a fixed physical momentum axis, set M_j(k)=sum_z |z_axis|^j ||k(z)||_op, j=0,1,2, with |z|^0=1. Matrix norm is bounded by sum of absolute entries. Neither this step nor projection replaces signed coefficients by absolute q-summation before the quotient. The true chosen-anchor partition and tie weights have total one. The actual lift has |z_axis|<=|z|_1<=8d_o(I). Hence for every j=0,1,2,
  h^2 M_j(k_<) <=64 alpha_A,
  h^2 M_j(k_>=) <=64 exp(-A m_L) alpha_A.
If all spin/color slots of the canonical exterior basis are counted separately this is exactly the factor64; any alternate redundant ordered basis must first pass the original prepared pair bijection rather than doubling the norm. The proof is finite aligned reindexing and |z_axis|^j<=64(1+d_o(I))^2, not an ambient-volume bound.

Let P=P_M(p e_axis) be the actual cumulative free band on the same stage and real momentum. It is an orthogonal projection. Write B_1=sup ||partial_axis P|| and B_2=sup ||partial_axis^2 P|| on the actual segment [-q_f,q_f], using the depth-uniform original Bands strip. For K(p)=sum_z k(z) exp(i z_axis p) and F=(1-P)KP, the exact product rule gives
  ||F'|| <= M_1+2 B_1 M_0,
  ||F''|| <= M_2+4 B_1 M_1+(2 B_2+2 B_1^2) M_0.
Both statements hold for short and long separately. Indeed P and 1-P have norm <=1; the two second derivatives of outer band factors contribute 2B_2 M_0, the double differentiated outer factors 2B_1^2 M_0, and the two mixed kernel/band terms 4B_1 M_1. This is the physical free band derivative bound on the literal measured kernel, not a new analytic callback on E'.

The scalar reading T(F)=2/3 Tr[(T_0^* tensor I_3)F] obeys |T(F)|<=8||T_0|| ||F|| using dimension12 and the original normalization. Define C_T=8||T_0||, C_1=64 C_T(1+2B_1), C_2=64 C_T(1+4B_1+2B_2+2B_1^2). Actual finite mesh q=q_f>0 and J_< = T(F_<'(0)) give the exact integral difference
  W_q-J_< = (1/(2q)) integral_-q^q T(F_<'(v)-F_<'(0)) dv
             + (1/(2q)) integral_-q^q T(F_>='(v)) dv.
Consequently
  h^2 |W_q-J_<| <= (q C_2/2+C_1 exp(-A m_L)) alpha_A,
  h^2 |J_<| <= C_1 alpha_A,
  h^2 |W_q| <= C_1 alpha_A.
The last inequality follows by applying the same M_j bound to the whole kernel, not adding two copies of alpha_A. This establishes the exact factor q/2 from integral |v|/(2q) and explains why the long kernel's nonzero zero-momentum value causes no mesh loss. The sign/tie convention must not be dropped before this equality. On the actual fitted mesh W_q=0, set C_w=max(1,2 C_1,C_2/2). At q<=exp(-L), L>=A m_L,
  h^2 |J_<| <= 2 C_w exp(-A m_L) alpha_A.
This is valid for the final complete measured support, not an earlier short cohort; grouped physical E values at identity use exactly the old-domain true all-good guard on that flat field. The derivative bound needs no positive physical mass gap.

## 2. Same-law fixed point and exact small radius

Assume actual integrated E'(z) on one common label list has the two original estimates
  ||E'(0)||_A <= C_A w(x)/L,
  ||E'(z)-E'(0)-z D||_A <= p g |z|   (|z|<=g),
where D is the actual unmasked free output-wave stencil after its original failed-indicator redistribution, ||D||_A<=C_D h^2 and |W_q(D)+1|<=C_q q. There is no independent adjustable D or fit. Let r=32 C_w C_A w(x)/(L h^2). The exact bounded linear W_q above and r<g/2, C_q q<=1/32, C_w p g/h^2<=1/32 give on the radius-r disk
  |Phi(z)|=|z+W_q(E'(z))|
       <= r/32 + (1/32+1/32)r=3r/32.
The common holomorphic label series (not a holomorphic moving selector) ensures Cauchy on circles of radius r/2 about |z|<=r/2 and therefore |Phi'|<=3/16. Thus Phi is a contraction on the closed half-disk with its actual unique fixed point z*. Iterates from zero remain in the half-disk; moreover |z*|<=3r/32. Therefore the actual fitted alpha_A satisfies
  h^2 |z*| <= 3 C_w C_A w(x)/L,
  ||E'(z*)||_A <= C_A [1+3 C_w(C_D+p g/h^2)] w(x)/L.
This explicit calculation uses the sharper fixed point image r*3/32, not a second tune. The original complex conjugation symmetry yields real z* at physical inputs. The fit parameter is held for marked insertion; this argument does not authorize changing the fit when a marked observable is inserted.

## 3. Actual equal-and-opposite stencil and reentry price

Apply the exact original finite stencil moment donor on the final short kernel. Add J_< times its eight signed nearest neighbor coefficients on the original short complete output stencil support, and its negative on the original nested support of exact cover m_L. The actual short projected constant stays zero and each first derivative becomes zero, using the original Ward covariance form. The full mesh reading is unchanged, because the two coefficients and their actual positions/anchors/lifts are exactly opposite on the flat all-good field. The larger tested domain is a true nested domain of the smaller; the difference of the indicators has an actual failed additional predicate. Retain its negative in the exceptional exponent, on the actual complete tested support. Thus the physical density and normalized mass of the same law are unchanged. No new root is used to regrade the old E.

For the true original norm price C_st h^2 per unit of the short+long measured stencil, including support padding cost exp(A m_L), the increment is <=C_st h^2 exp(A m_L)|J_<|<=2 C_st C_w alpha_A. Hence alpha after this wave moment restoration <=(1+2C_st C_w) alpha_A. The scalar affine/finite gauge reset and forced attachment receiver remains the original one. If its regular price factor is R and its independent true exceptional bound is <=w(x)/1000, then it suffices to choose the physical L (before h and x) for
  L >=1000 R(1+2C_st C_w) C_A [1+3C_w(C_D+1)].
Here p g/h^2<=1 (already implied after delay); so the stated output E norm <=w(x)/1000 follows literally and the chronological receipt reenters the next same threshold. These are actual finite selected-law consequences of the upstream physical integrated coefficient estimates; they do not prove those estimates or the exact scalar reset source. The positive all-role rooted cap, wave difference E'(z)-E'(0)-zD, complete all-depth covariance and required measured prior bank must still be proved on the same source. No native elaboration or score is claimed.
