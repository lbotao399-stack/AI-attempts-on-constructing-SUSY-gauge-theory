# All direct first-Wilson-step fine Hessian cell terms on one opposite-color E-probe wave

Same original primary November PDF 693327be07b624cd7c98344da10f6c6bab533fbb, commit 6ca21d98b4022263fd7f2a3de5b5913b8495ee02; actual Wilson startup (Lemma16.1), original nearest-group rooted frame and centered line kernel §7.1 and true matched Cartan affine stationary action. Use the independently accepted opposite-color Q0 mixed-frame jet and its held fine-bond Hessian. This completes the direct **local fine Hessian at the root and its centered fine plaque cell** on that wave, not the coarse Schur inverse trace. The charged wave is in the given Landau chart; do not treat its cell density as translation invariant on arbitrary affine background.

## 1. Shifted rooted frame jet
In a relative centered patch let the two Cartan background link components be \(a x_1+c_0,\ d x_2+c_3\) in directions 0 and 3. Add the original transverse logarithmic mode u(x1)v in direction0. The previous actual mixed-frame identity becomes
\[
 A_x=(a x_0x_1+d x_3x_2)/2+c_0x_0+c_3x_3,\quad B_x=x_0(u(x_1)+\bar u)/2,
\]
\[
 C_x=(a/2)\mu_D\bar u x_1-(d/6)x_0x_3x_2\bar u
 - (c_0/2)\mu_D(u(x_1)-\bar u)
 - (c_3/6)x_0x_3(\bar u-u(x_1)).
\]
These are the mean-zero-frame logarithmic coefficients; rooted normalization subtracts C at the patch root, since A,B vanish there. Indeed the exact ordered cross identity is unchanged, with P0 and P3 having added c0,c3 terms. The c0 addition to \(E(A_zR-B_zP_0)\) is \(c_0\mu_D(u(x_1)-\bar u)/2\). For the c3 addition to the ordered P3R term the signed counts σ over the 24 coordinate orders are −4 when t1=x1 and +4 when t1=z1. It gives the displayed c3 term; other new averages vanish by centered factors. This also passes direct exact ordered enumeration on a three-site centered arithmetic array for nonzero constants c0=5,c3=7 (all81 basepoints, each81 endpoints and24 orders). The true finite patch of the numerical fixture is still n55.

## 2. Original outgoing noise rows at the root

Use the same matched background \(a=d=-b/L²\), b=t_s/4 and true opposite-color stationary linear wave u of p=(0,π/2,0,0). The 0-bond fine noise Hessian term at epsilon² divided by κb² was independently evaluated as \(H_0\in(0.0466463221,0.0466463222)\).

For the 1-bond the straight fine links in direction1 are identities; samples are the two differently rooted frames' product \(h_0(x)h_1(x+Le_1)^{-1}\). In the translated frame use c0=aL, c3=0, u multiplied by q=e^{ip}=i. Then A1=A0+aLx0, B1=qB0, C1=q[C0−aL μ_D(u(x1)−u(0))/2] after the root normalization. The order epsilon eta imaginary term of this frame product in the perpendicular w=e×v direction is exactly \(C0-C1-A0B1+A1B0\). Its weighted mean is
\[
 J_{1,\,\mathrm{dir}\,1}
 =a\{q L\mu_D(\mu-u(0))/2
   +(1-q)s E[Y u(Y)]/4+Ls(\mu+\bar u)/2\},
\]
where s=E Y², μ=E u. Here \(EC0=0\), \(E A0B0=a s E[Y u]/4\), and \(E x0B0=s(\mu+\bar u)/2\). The actual background Q1 is identity and the scalar mean denominator is even in epsilon, so it does not modify this first-background tangent; the flat output derivative is zero. The left-coordinate BCH correction is a flat transverse input profile x1u in direction0 and therefore has zero Q1 derivative at flat (the weighted rooted correction average is odd in x0). Thus this displayed J1 is also the actual left-coordinate first-background tangent on the outgoing 1-bond.

For the 2-bond the translated fields use c3=dL and the same u; differences are proportional to x0x3 and their weighted means vanish. This includes the cross terms from A1−A0=dL x3 multiplying B as well as the c3 frame term. For the 3-bond the adjacent frames coincide by translation, so its first-background conjugation variation is −2 E B U3 with U3=L d x2, zero by x0 parity. Flat derivatives on directions2,3 vanish. The actual complete local root noise fine-Hessian coefficient in these conjugate Fourier directions is therefore \(\kappa b²(H_0+|J_{1,\rm dir\,1}/b|²)\), with no other positive bond contribution at order epsilon². This is the Hessian at matching, so the differentiated noise force vanishes and no second predictor derivative multiplied by the force is omitted. All source read orientations and path signs are retained.

## 3. Actual full Wilson fine plaques in this cell

For the left fine tangent h(x)=eta u(x1)v (and conjugate zeta), the only changed Wilson plaquette planes are 01 and 03. On plane01 the Cartan transport between the two direction0 edges is exp(±e ε b/L²); cyclic trace and commuting v-color tangent exponentials combine the h difference. The chord Hessian is cos(ε b/L²) times the squared difference of the conjugate modes. Its epsilon² coefficient per coarse cell, divided by b², is \(-\frac12\sum_l D_l |a_l|²\) by alias orthogonality and the true L⁴ cell count. Plane03 is the group commutator of the perturbed U0 with the background U3. Its cost at a single real tangent is exactly \(2\sin²(\epsilon d x_2)\sin² h\), using quaternion conjugation of e by exp(hv). Its mixed eta zeta ε² coefficient is \(4d²x_2² |u(x_1)|²\). The centered uniform fine-cell mean of x2², denoted μcell=(L²−1)/12, gives per coarse cell divided by b² \(4\mu_{\rm cell}\sum_l|a_l|²\). Plane02 does not vary since the fine wave is independent of x2 and U2=1; the other planes have no perturbed edge. Thus both actual Wilson contributions have been included, with the explicit centered lower-corner cell density, not a fitted effective metric.

## 4. Exact directed evaluation

n55, L3,J6,κ1 structural as before. Use the exact Q(sqrt3) stationary linear aliases, true weight and actual patch moments. The supplementary checker computes J1 complex real/imaginary components by exact rational quadratic-field arithmetic and all directed bounds by rational square comparisons. It obtains
\[
 |J_{1,\rm dir\,1}/b|²\in(1.5509954109,1.5509954110),
\]
\[
 H_{\rm Wilson}/b²\in(0.0122241975,0.0122241976),
 \quad H_{\rm noise}/(\kappa b²)\in(1.5976417330,1.5976417331).
\]
For κ1 the literal direct local fine-Hessian cell total at order epsilon² in these conjugate wave directions, divided by b², is in (1.6098659305,1.6098659306). The large charged root-frame term in direction1 is real in this calculation and cannot be ignored in the local fine Hessian. It can cancel or combine with other components after the original gauge quotient, inverse and outer source response. This result is not the completed inverse contraction: unlike the commuting Cartan sector, the actual charged-color curved stationary inverse has magnetic translation mixing and cubic exchange. The chosen root and fine-cell density are explicit, and there is no claim that these charged Fourier-source values can be summed as a translation-invariant mode without the true covariant transport. All source-free quantum fluctuation, paired normalization and selected inherited-history data remain.

## Independent audit
944_ward_math: narrow ACCEPT direct opposite-color local root+fine cell Hessian. Shifted c0,c3 centered C terms and root subtraction consistent; actual Q1 product h0 h1 inverse epsilon eta imaginary C0−C1−A0B1+A1B0, q=i shifts u and c0=aL; flat left BCH profile has zero Q1 read. Q2/Q3 parity cancellations. Wilson 01 cyclic trace cosine and 03 true commutator cost 2sin²(epsilon d x2)sin²h, mixed 4d²x2²|u|², literal L⁴ cell count. Independent PASS6. Explicit Landau root/cell, no translation-invariant charged block, full H inverse or physical correction.
