# Native actual scalar C2 and C6 lower: shortcut thresholds are not attainable

This is a strict lower for the ACTUAL matched scalar gauge trace from the prior AP temporal proposal, not a surrogate pure-Haar or frozen field. Original N6, beta8, m0; π1(U)=v_W(U)F00(U)/S1 native and normalized, K_G original normalized one-step beta8 Wilson gauge kinetic with all Gauss site holonomies imposed. C_j=Tr[(K_G^1/2 π1 K_G^1/2)^j]. Exact checker proves log C2>36 (outward lower display 36.0201455899), above the required <32.1671. Same proof gives log C6>108, above the required <96.5013. Thus both scalar sufficient tests are unavailable under the current 128-nat Fock envelope. This is NOT a lower bound on true fermionic AP heat pressure, nor evidence original G1 fails: the actual Fock heat interplay can reduce the scalar upper, and constants can change.

## Uniform native F00 profile, with actual nonbacktracking graph

Original F00²=a^(2q) det H, H=[[4B,P†],[P,−4B]], q=1296, a=1/4. Multiply H by diag(I,−I) (det +1 because q even) and unitarily rotate lower spin row by ε. Since P=ε L and L=(i/2)Σ_j σ_j(T_j−T_j†) Hermitian, this is exactly 4I minus native spatial Wilson hopping H_W, using Hermitian projectors (I±γ_j)/2 and γ_j=[[0,iσ_j],[−iσ_j,0]]. Each direction with both orientations is unitary (orthogonal projectors multiplying unitary adjoint translations), so ||H_W/4||≤3/4. The convergent log determinant series has actual closed spatial paths. For any cyclic path, opposite-direction consecutive projectors annihilate; same direction contributes norm 1, perpendicular turn norm 1/sqrt2<.71. To bound spin trace of all such products, write each rank-2 projector as U_i U_i† and bound the cyclic 2×2 product of overlaps; factor2. Color adjoint transporter contributes trace modulus≤3.

Count actual torus N6 closed nonbacktracking words per origin and first direction using a dynamic integer recurrence with weights 100 for a straight step, 71 for turns, including closing turn. Weight divides by 400^n (including 4^-n) and contributions multiply by 1296×3/n = (1/2)·(2 spin)·(3 color)·216 sites·6 first directions/n. Exact sum through n=50 plus upper spectral tail (2592/2)(.75^51)/(51(1−.75)) proves uniform |log F00|<8.107. No numerical determinant or ensemble dependence in this envelope.

## Stronger native spatial normalizer by 430 Haar-independent plaquettes

Take the exact axial tree (180 nonwrap x links, 30 nonwrap y links at x0, five nonwrap z at x=y=0). The gauge-fixed spatial integral has 433 free raw links. Select 430 native plaquettes:
- the earlier 360 xy/xz nonwrap-x faces and 30 yz nonwrap-y faces at x0;
- 35 x-wrap faces whose yz offsets form a spanning tree (30 xy across x seam with y nonwrap, plus five xz across x seam at y=0);
- five yz faces across y seam at x0 with z nonwrap.
Independent Haar follows via leaf deletion: integrate x-wrap raw links along the yz tree; then remove original 360 x-direction chains backwards from x5 to1; then remove y-wrap links along z; then remove 30 original yz chains backwards. Each selected face has a free raw edge not in any other selected face remaining, as independently checked by exact incidence elimination on 430 entries. Integration over such a raw Haar edge sends that face holonomy to independent Haar. Three free raw holonomies remain, not asserted to be face coordinates.

Translate/rotate this selected set over a spatial automorphism group transitive on all 648 unoriented plaquettes (characters do not depend on orientation). Each face appears in fraction 430/648 of the sets. Write the real spatial integrand as geometric mean over the sets with increased coupling β*=8·648/430=2592/215 and use Hölder. Exact genuine S_W=∫v_W≤[ e^-β* z(β*) ]^430 with z(t)=2 I1(t)/t. Combined S1≤e^8.107 S_W. This is an actual matched denominator bound, stronger than simply discarding 258 non-axial factors.

## True Gibbs variational calculation on two or six slices

In C2 integral separately fix each pair of spatial raw gauges to axial tree (π1 and K_G gauge invariant separately). Two edge kernels are two independent integral Gauss site fields h,h′; they are not ignored or identified. Trial probability: all 433 free spatial raw links of each slice and each of 216 sites in each holonomy field independently distributed with exact Haar density e^(44u)/z(44). Tree links fixed identity. Let a=I2(44)/I1(44). The true count of spatial faces with k free edges is (0,40,350,40,218), verified on fixed tree. Mean spatial fundamental trace for each such face equals a^k. Mean for each temporal Gauss edge is a^4 if raw link free (both U,V and two distinct h-sites) or a² on tree. Entropy per tilted Haar variable is 44a−log z(44) and no missing orientation multiplicity.

For any cycle j≥2 every neighboring pair under trial is independent even while whole weighted integrand couples them. Linear expectation of log weight plus entropy therefore scales exactly j/2 relative to C2 calculation below. For C2, real log lower is
   16(Σ c_k a^k −648)
   +16(215 a²+433 a^4) −1296 log z(8)
   +860(β*−log z(β*))
   −1298(44a−log z(44))
   −4·8.107 .
The factors include two physical Gauss fields (432 site variables), not one; common two paired S1 factors and both F00 numerators account for the conservative last term. This is Gibbs variational Jensen on the original normalized integrand, not a matched estimate obtained by using the trial as the physical distribution. Positive-series Bessel rational intervals and exact atanh log intervals prove strict >36, and triple yields >108 for C6. No numeric-only tolerance, newly sampled fields, GPU or publishing.

Replay python -B -W error check.py. Scope remains: target original full AP pressure (determinantal time Fock factor retained) is unmeasured, cannot conclude failure.
