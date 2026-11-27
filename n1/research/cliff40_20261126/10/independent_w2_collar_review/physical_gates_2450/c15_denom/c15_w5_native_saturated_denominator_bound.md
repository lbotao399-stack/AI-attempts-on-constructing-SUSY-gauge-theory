# C15 genuine fixed-V saturation denominator: positive massive range and negative-mass budget

This uses the SAME original Q5 lifted/congruent signed saturation
and two coarse χχ probes as c15_w5_signed_native_chichi_cofactor.md
228b9ac6722e375b7231a3e55920daf486e0bd567ab7ebb6c44452e3394b0e83.
No E07 bare mass, denominator, AP ensemble, or geometric chart is
imported. Pin original /15_majorana_block.md 17afe8b9a789252b287ff4faab11af546ad16052
§1.3 lines 25–37, Q4/Q5 131–170; native October Block.lean
b5b53828c5fb3fe94e1a69a4b0a24625371290ad 32–51, 53–79.
Literal fine N=6 and coarse side 2, ratio L=3, b=1, original AP seam.
Use same actual fixed V/complete tag kernel, independent parameters
β_W=8, z=β_noise·penalty=log2 in the numeric constants below.
Any fixed V is allowed in these bounds. These are finite regulator
intervals, not physical mass tuning or Calendar membership.

Let dω be the positive genuine lift (Wilson, normalized
fine Pf(C_f T_f), native ℓ K_t, all U Haar), T_f=D_W+Q^TQ,
and P0=Pf(C_c D')/Pf(C_c), D'=I−QT_f^-1Q^T. Positive
physical dilation may be canceled from both channels as
in the original exact saturation identity. Let μ=ω/∫ω.
The actual signed denominator in those units is E_μ P0,
not a different absolute or unconditioned law. Restoring
its unnormalized value multiplies by the same positive ∫ω.

**Uniform positive massive interval.** At real m>0,
Re D_W≥m by the literal Wilson staggered seam formula.
All configurations have positive unlifted charge Pf by
continuation from large positive m with no singularity.
The true Q5 Schur inverse identity gives
   ||D'^-1||=||I+Q D_W^-1 Q^T||≤1+1/m .
Q is a contraction in the original centered normalization.
Hence pointwise P0≥(m/(1+m))^96 and
E_μ P0≥(m/(1+m))^96>0 for each m>0.
At m=0 P0≥0 by pointwise continuity, but this formula
cannot supply a strict pointwise lower bound.

**Positive-mass local cube, including m=0 and small negative m.**
At U=I the original unconstrained AP fine D_W(0) has
min singular ≥2 sin(π/12)>1/2. This follows from the
actual free symbol: antiperiodic time p0 is an odd
multiple of π/6, and spatial Wilson-Laplacian terms
add nonnegative contributions to the real part. On the
product fine fundamental link cap ||U_e−I||≤1/128,
the Wilson hopping perturbation norm is ≤16/128=1/8
(by eight hop projectors and adjoint chord ≤2×fundamental).
For |m|≤1/108, min singular >1/3 uniformly on that cube.
The cube is covered by direct field paths to I and
mass continuation with no crossing throughout the
whole compact subchart, so normalized unlifted Pf>0
there, and Q5 gives min singular D'>1/4, P0>4^-96.
Thus m=0 already has strictly positive fixed-V
denominator, not only a.e. nonnegativity; below also
bounds its weight from the actual positive μ.

**Actual necessary negative spectral event.** At a negative mass
m=−a, if the unlifted normalized Pf is negative then
an eigenvalue of D_W(0) in [0,a] on the real axis must
have been crossed under mass continuation. One can
also just use the rigorous sufficient accretivity
test: if the smallest Wilson Hermitian Laplacian exceeds a,
no sign-changing real eigenvalue is possible. The temporal
term alone is direct-summed over 216 actual fine spatial
columns. Let H_x be the original fundamental temporal
winding at a column x, with adjoint principal rotation
angle θ_x∈[0,π]. AP temporal shift power T_0^6
is conjugate to −Ad(H_x) there. The nearest temporal
eigenphase to 0 has angle (π−θ_x)/6; hence minimum
of the temporal 1−Re T_0 is at least
min_x[1−cos((π−θ_x)/6)]. Negative P0 therefore implies
that some actual column has
 |ReTr(H_x)/2| ≤ sin(3 arccos(1−a)) ≤ 12 sqrt(a),
for 0≤a≤1/108. The first equivalence uses
θ_x=2 arccos |ReTr(H_x)/2|, and 6 arccos(1−a)<π in
this window. The last bound follows from
1−cos x≥2x²/π² and π<4. Equal bound cases are harmless
for the sign-excluding implication; the bad threshold uses
a closed inequality. Positivity outside this event is not
a probability estimate, and presence of such a winding
does not imply a negative Pf.

**Pay the true condition under μ, not under bare Haar.**
Fix all but one actual fine temporal link in a particular
column and integrate it (sum all native labels first).
Wilson density ratio between two choices is at most
exp(12 β_W)=exp(96) as six plaquettes contain that link.
Local T_f perturbation rank ≤48: at most 24 from the
two endpoint spin/color hopping blocks and at most
24 from the possible original one-cell 12-row Q block,
since every Q path stays within its centered cell.
The absolute norm is ≤3: at most 2 from the mutually
endpoint-routed one-hop changes and at most 1 from
difference of positive contractions Q^TQ. Real
|m|≤1/108 gives uniform inverse bound ||T_f^-1||≤108
by actual Q4. The oriented positive lifted Pf ratio
is bounded by (1+3·108)^24=325^24: determinant of
I+finite rank matrix has at most 48 eigenvalues
other than 1, modulus ≤325, and Pf uses its square root.
The same pointwise bound holds in reverse. The actual
summed native K lies between e^-128z and 1 times
its common inverse normalizer in the original price convention;
equivalently its global ratio ≤e^128z.
Positive complete label prior sums to one, so branch
variation does not invalidate that ratio. No sharper
locality assumption on the actual native K is made.

Hence the fixed-V μ conditional density relative
to Haar of the one temporal link is ≤
   C_link = 2^(192+128) 325^24 ,
using e^96<2^192, z=log2. The winding is a Haar
translate/inverse in that link while other links are
fixed, so the unweighted probability of real
coordinate absolute value ≤12 sqrt(a) is bounded
by 24 sqrt(a). Sum over all 216 columns under the
actual μ:
   μ(P0<0) ≤ min(1, 5184 C_link sqrt(a)).
This is a strict genuine conditional finite energy
certificate, albeit far too pessimistic for natural tuned
negative masses. It bounds the negative sector's
frequency only. For its weighted cost use the proved
same-law Pf envelope |P0|≤109^96 throughout that m
window by the preceding cofactor note (R≤1+a/(m+1/54)^2).

A conservative global lower μ-weight for the positive cube:
   B = [(1/128)^3/24]^5184 /
         [2^(192·1296+128) 1080^7776] >0 .
Indeed one Haar unit quaternion cap around I has mass
at least (1/128)^3/24, e.g. integrate sin²(theta) with
sin theta≥theta/2 and pi<4. There are 5184 original
fine positive link labels. Wilson action ranges over
[0,12·1296], the lift gap is ≥1/108 and ∥T_f∥<10,
so its Pf ratio is ≤1080^7776; native full ratio is as
above. The compact minimum/maximum total positive
density bounds therefore give μ(cube)≥B even under the
actual fixed V. This is not a coverage estimate from
unweighted Haar alone.

Together one sufficient ACTUAL sign certificate is
   E_μ P0 ≥ B 4^-96 − 109^96·5184 C_link sqrt(a) .
In particular for a≤min{1/108,
 [B 4^-96/(2·109^96·5184 C_link)]²}, the denominator
is ≥ B 4^-96/2>0 on this full native law. At a=0
the sharper B 4^-96 holds. This extremely small
interval is an explicit mathematical existence bound,
not an operational/physical reach; the replay counts
its bound's denominator size and makes that plain.
At fixed negative a of scientific interest the actual
Pf-weighted temporal-winding negative event budget or
a strong direct same-law sign certificate is still
needed. Nothing assumes pointwise P0≥0 for all small
negative m. These denominator statements may be fed
to the exact cofactor 8-jet gate with the SAME angle
law, but they do not compute its numerator or sign.
No sampling/GPU/Git.

