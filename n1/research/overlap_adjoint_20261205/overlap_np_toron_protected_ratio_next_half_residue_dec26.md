# Next allowed half-power of the protected centered neutral ratio: explicit finite source residue

December 27, 2026. Research-only. Same actual fixed finite equal-extent AP adjoint overlap SU2, positive massless trivial-center ensemble. Inputs np-toron-neutral-fierz-ward-bridge-dec27.md (exact sym Fierz discrepancy F=O(S), fixed-N raw ratio), np-toron-mellin-half-power-audit-dec27.md, np-toron-local-plaquette-half-power-dec27.md (log-Coulomb exact S_*, P6, vacuum density derivative), np-toron-local-half-power-volume-dilution-dec27.md (D,J constants and exact vacuum coefficient). No continuum or κ claim. Coordinate with independent 944_math: no symmetry presently forcing the actual next protected half coefficient to vanish.

## 1. Ratio expansion and exact denominator subtraction

Fix β-independent raw centered separated profiles/finite test sums. Let M mean the symmetrized opposite-chiral scalar pair (M+M−+M−M+)/2 in field order, with nonzero central free reflected value M0. Let F mean the symmetrized Fierz discrepancy Σ A_μ A_μ+4M, including the full centered finite four-slot polynomial and axial singleton products. Write I_F,I_M,Z for their unnormalized integrals with actual W Pf source density (at zero modes use Pf minors, not inverse). On fixed finite graph the protected ratio R=−Σ⟨AA⟩/(4⟨M⟩)=1−I_F/(4 I_M) exactly: vacuum normalization cancels before expansion. This applies to the raw common normalization, not independently fitted charged/axial reference fields.

From F=O(S), Mellin proof suppresses leading indices 0 and1 in I_F. Put L=logβ and p=(9V−3)/2. The expansion has

  I_F=β^-p−1 [b2^F L+a2^F+a3^F β^-1/2+O(β^-1 L)],
  I_M=β^-p [b0^M L+a0^M+a1^M β^-1/2+O(β^-1 L)], b0^M!=0.

The half terms a3^F,a1^M have no direct log by angular parity. Let N0=b2^F L+a2^F, D0=b0^M L+a0^M. Then straightforward division gives

  β^{3/2} L [I_F/I_M−β^-1 N0/D0]
       → H = a3^F/b0^M− b2^F a1^M/(b0^M)^2.             (1)

For R itself multiply H by −1/4 and subtract 1−β^-1 N0/(4D0). The denominator half term now contributes at the SAME /L order if b2^F!=0, unlike a purely 1/log-leading numerator. If using normalized ⟨F⟩ alone its analogous coefficient is a3^F/b0^Z−b2^F a1^Z/(b0^Z)^2; dividing normalized ⟨F⟩ by ⟨M⟩ gives (1), not that vacuum-only combination. All larger inverse-log terms are subtracted by the exact leading rational logarithmic expression, not a truncated expansion in 1/L.

## 2. Exact half-pole and leading-log residues

Use local log-Coulomb coordinates near each enhanced center, exact S(h,z)=S_const(h)+|y|² in normal Morse coordinates, with h the normalized constant mean, y the transformed zero-mean normals. On equal extents N, V=N⁴,

  P4=c e2, c=2;   P6=−c/(3N²) T,
  e1=Σ|h|², e2=Σ|hμ×hν|², e3=det(HHᵀ),
  T=Σ_{μ<ν}(|hμ|²+|hν|²)|hμ×hν|²,

and S_const(rω)=r⁴(P4(ω)+r² P6(ω)+…), no odd action jets. Integrate y Gaussian: β^-k/2 Σ_m β^-m c_m^F(h), k=9V−9. Use notation f4,f6 for homogeneous degree4,6 Taylor terms of c0F; f10 constant and f12 degree2 of c1F. F(h,0)=O(S_const(h)) guarantees c0F terms degree<4 vanish; odd degrees cancel by signed-r angular pairing. Similarly c1F odd part does not enter relevant residues.

Exact half coefficient from Mellin r pole s=9/2 (m=0) and s=7/2 (m=1), no other terms or regular Morse-Bott patches can contribute:

 a3^F = Σ_centers [
  Γ(9/2)/4 FP∫S11 P4^-9/2 (f6−(9/2) f4 P6/P4)
 +Γ(7/2)/4 FP∫S11 P4^-7/2 (f12−(7/2) f10 P6/P4) ].       (2)

FP denotes the angular Mellin continuation from convergent Re s<3; the indicated half-order s is not a t-pole. At the leading log index2, m=0 radial s=4 with f4 and m=1 radial s=3 with f10 give double poles exactly when the angular residue nonzero. The coefficient is

 b2^F = Σ_centers [
  −Γ(4)/4 Res_{s=4}∫ P4^-s f4
  −Γ(3)/4 Res_{s=3}∫ P4^-s f10 ].                        (3)

Radial residue −1/4; Gamma and β^-s give positive derivative contribution to log after shifting contour right; hence the signs. These are actual source Taylor/derivative formulas, not estimates from leading asymptotics. Regular patches contribute to a2^F, not b2 or a3.

## 3. Explicit source jets from centered overlap response

On a central chart D is invertible. Let Bcall(h,y) collect each spin mismatch q−r^T of the centered contraction S=−(D^-1−I)C^-1 at relevant ordered colors/sites, and each axial singleton mean. Let P(B,B) be the symmetric quadratic Wick form including the profile sum (2 det of mismatch per color/site pair, plus axial singleton products). Words field-order phase i^4=1. F source density exactly vacuum density a_Z(h,y) times P(B,B) on this chart. No cutoff-removed inverse is needed outside central where it is smooth source polynomial. Let Bred(h)=B(h,0)=B2+B3+B4+… homogeneous jets starting degree2: it vanishes on commuting h and therefore its derivative at identity along each one-holonomy direction zero. Vacuum leading normal amplitude c0Z(h)=c00+α e1+… with c00=π^{k/2}a_Z(0,0)>0, no linear jet by color/symmetry.

Then

  f4=c00 P(B2,B2),
  f6=c00[2P(B2,B4)+P(B3,B3)]+α e1 P(B2,B2).             (4)

For normal y chart with action |y|², Gaussian coefficient is

  c1F(h)=π^{k/2}/4 Δ_y[a_Z(h,y) P(B(h,y),B(h,y))]_{y=0}.

Explicit product formula is π^{k/2}/4 times:
(Δa_Z) P(B,B)+4 Σ_i a_{Z,i} P(B,B_i)
 +2 a_Z Σ_i [P(B_i,B_i)+P(B,B_{ii})].

Use B_i(h)=∂_{y_i}B(h,0)=B_{i0}+B_{i1}+B_{i2}+… (homogeneous in h). At the center the scalar vacuum density derivative in y vanishes by global color invariance in equivariant normal coordinates (no invariant linear adjoint form). Thus the first two needed terms reduce to

  f10=(c00/2)Σ_i P(B_i0,B_i0),
  f12=(c00/2)Σ_i[2P(B_i0,B_i2)+P(B_i1,B_i1)+P(B2,B_{ii,0})]
          +(α e1/2)Σ_i P(B_i0,B_i0).                     (5)

Exact normal Morse y depends on h; its derivatives are part of B_i and B_ii, and cannot be replaced by an unrelated free gauge normal chart. All jets can in principle be computed by finite differentiation of literal D sign operator, matrices and Gaussian coordinate map, no gauge integration or moment extrapolation needed. Equations (4),(5) and residue (2) show precisely which higher responses are missing: leading mismatch B2/B_i0 or known B_hv does not determine B3,B4,B_i1,B_i2,B_ii0.

Denominator M: along constant flat h, the raw conditional sym pair value is M(h)=M0+M2(h)+… with M2 homogeneous quadratic; no linear gauge-invariant color jet. Its quadratic term can be computed from centered free shifted momentum covariance for one-axis commuting holonomy h=θ n in each axis, or direct differentiation of the actual finite constant-link D. In real color basis let q^{ab}=q0^{ab}+θ q1^{ab}+θ² q2^{ab}+… at these flats. Then scalar M quadratic is sum color/site weights of det q1 + determinant polarization det(q0+q2)−det q0−det q2 (because M=Σ det q on flat), with q2=half second derivative. This avoids incorrectly squaring a single complex root-color block in a charged-color basis. Full h quadratic must be color-invariant combination Σ_{μν}m_{μν} hμ·hν. Its O(4)-average is m_avg e1, m_avg=(Σ_μ m_μμ)/4, precisely accessible from one-axis derivatives. Because c0M=c0Z M(h,0), denominator residues are

  b0^M=M0 b0^Z,
  a1^M=M0 a1^Z − c00 C_sv c^-7/2 D m_avg             (per center),
  a1^M/b0^M = a1^Z/b0^Z − (4D/√c) m_avg/M0.             (6)

Signs follow from the exact homogeneous trace deficit D. In (6) combine all equivalent center contributions with same transported c00 and M0; center-invariant adjoint centered sources ensure equivalence. Thus vacuum half contribution known exactly for this graph, but M's own second-order reader remains an independent finite observable.

## 4. Eliminate all angular residues using invariant polynomials and three universal constants

Angular average under O(4) mixing the four color vectors is legitimate for every integrand with invariant P4=e2 c, initially in convergent Re s<3 then by analytic continuation. This is a computational average, not a claim full lattice action has continuous O(4) column symmetry. After right O(4) and fixed color adjoint SO(3) averaging, any even-degree invariant polynomial is a symmetric polynomial in λ1,λ2,λ3 (squared singular values): restrict to diagonal singular-value form, individual sign flips and permutations realized by orthogonal transformations. Thus f4, f6 and f4P6 have averaged forms

  bar f4=u e2,
  bar f6=v e1 e2+w e3,
  overline(f4 P6)=x e1 e2²+y e2 e3+z e1² e3.               (7)

Here u,v,w,x,y,z are scalar coefficients determined by the fixed source profiles and exact derivatives. For f4,f6, commuting vanishing excludes e1² and e1³ respectively. For the product f4P6=O(e2²), polynomial degree five in λ excludes e1⁵ and e1³e2 (test λ3=0, λ2→0), leaving the three terms stated. In general overline(f4P6) is NOT bar f4 times bar P6: anisotropic correlation matters. Let f10=a (constant), bar f12=d e1. Since f10 constant, averaging the other m=1 product is just a times bar P6=−c/(3N²)[(2/3)e1e2−e3].

Write D=3√π/4, J=√π/28 as previously derived. A third constant K=√π/4 will be proved in §5. With C_sv the fixed positive singular-value angular constant, the six relevant angular integrals are

 Γ(7/2)/4 FP∫ P4^-7/2 e1 = −C_sv c^-7/2 D,
 Γ(7/2)/4 ∫ P4^-7/2 e3/e2 = C_sv c^-7/2 J,
 Γ(9/2)/4 FP∫ P4^-9/2 e1e2 = −(7/2) C_sv c^-9/2 D,
 Γ(9/2)/4 ∫ P4^-9/2 e3 = (7/2) C_sv c^-9/2 J,
 Γ(9/2)/4 FP∫ P4^-9/2 e1²e3/e2 = −C_sv c^-9/2 K.

(The first and third are really one integral with e1=1 on the sphere, changed s and factor e2; likewise second/fourth.) Thus per center the exact residue (2) becomes

 a3^F = C_sv c^-9/2 X − C_sv c^-7/2 Y,                  (8)
 X=−(7/2)D (v−9x/(2c)) +(7/2)J (w−9y/(2c)) +(9/(2c)) z K,
 Y=(d+7 a/(9N²))D + 7a J/(6N²).

Leading log (3) reduces to the vacuum log residue because bar f4=u e2: Γ(4)/Γ(3)=3 and P4=c e2. Hence

 b2^F/b0^Z=(a+3u/c)/c00.                                  (9)

Since b0^Z=c00 C_sv c^-3/4 per center, inserting (6),(8),(9) into (1) gives a single exact finite coefficient test:

 H = (1/(M0 c00))[4 c^-3/2 X −4 c^-1/2 Y
                    −(a+3u/c)(a1^Z/b0^Z−(4D/√c)m_avg/M0)],           (10)

with a1^Z/b0^Z=−6√(2π)(Δ_N+1/8)/N² on equal extents. All angular constants in this formula are explicit. The undetermined data are finite source derivative coefficients and the common free reader value, not an ambiguous choice of contour/Cauchy summation. They may be computed for a fixed graph/profile without asymptotic extrapolation.

**Consistency check on exact S derivative:** for the local total action source F=W Pf S one has f4=c00 P4, f6=c00 P6+α e1 P4, f10=(k/2)c00, f12=(k/2)α e1. Equations (7)–(9) give b2^F=(k/2+3)b0^Z=p b0^Z, a3_m0=(7/2)a1^Z, a3_m1=(k/2)a1^Z, total a3^F=(p+1/2)a1^Z exactly as required by I_F=−∂β Z. This checks all half residue factors and normal order.

## 5. Additional universal finite deficit K=√π/4

For the last angular integral in §4, consider homogeneous quartic model with trace-squared times e3/e2, a degree-six source. In ordered squared-singular variables x≥y≥z≥0, rescale λ=(cβ)^−1/2 times these variables. Overall integral scales (cβ)^−9/2. Substituting y=a/x,z=b/x produces radial density

 F_K(x)=∫_{0≤b≤a≤x²}(a−b)e^−a-b-ab/x²
      (1−a/x²)(1−b/x²)(1+(a+b)/x²)^2
      ab/(a+b+ab/x²) da db.

Its large-x limit C_K is the same integral without x corrections, finite. The difference C_K−F_K=O(x^-2) at infinity by polynomial moments, bounded at zero, though not manifestly positive pointwise. Thus K=∫_0∞(C_K−F_K)dx is absolutely convergent. Smooth outer cutoff in largest singular value gives leading regular term C_K√(cβ) times cutoff integral, and constant −K ; this finite deficit is exactly Γ(9/2)/4 FP angular coefficient with sign and C_sv c^-9/2 as used above. Cutoff invariance as in trace deficit proof. There is no relevant log at s=9/2.

Exchange integrations by absolute convergence. Put b=a t, x=√a/u, A=1+t, B=1+t+t². Integrate a with Γ(9/2), obtaining

 K=Γ(9/2) ∫_0^1 [t(1−t)/A] [
      A^-9/2 +∫_1∞ (A^-9/2−P_K(r,t)(A+t/r²)^-9/2)dr ] dt,

 P_K(r,t)=(1−1/r²)(1−t/r²)(1+A/r²)^2 A/(A+t/r²).

Set u=1/r, g(u)=A P2(u)(A+t u²)^−11/2,
 P2(u)=1+A u²−B u⁴−A(1+t²)u⁶+t A² u⁸.
Then g(0)=A^-9/2, g(1)=0; integrate by parts as before and cancel the factor A. The bracket averaged with outer t(1−t) becomes the finite polynomial integrals of

 −P2'(u)/u (A+t u²)^−11/2 +11t P2(u)(A+t u²)^−13/2.

Use v=u/sqrt(A+t u²), upper v*=1/sqrt(1+2t); all resulting powers (1−t v²) have nonnegative integer exponent. Finally let z=sqrt(1+2t), x=z², t=(x−1)/2. The rational integrand in z has partial fractions

 R_K(z)= (9/28) z^-6 +(81/140) z^-4 +(59/28) z^-2
   +(32768/63)/(1+z²)^6 −(16384/21)/(1+z²)^5
   +(37376/105)/(1+z²)^4 −(6656/105)/(1+z²)^3
   −(32/15)/(1+z²) −13/1260.

This expression follows directly by expanding P2 coefficients and integrating each u^{2j} term using
 ∫ u^{2j}(A+t u²)^−s du = A^{j−s+1/2}∫_0^{v*} v^{2j}(1−tv²)^{s−j−3/2}dv.
A primitive is

 −9/(140 z⁵)−27/(140 z³)−59/(28z)
 +(16384/315) z/(1+z²)^5 −(4096/105) z/(1+z²)^4
 +(4352/315) z/(1+z²)^3 +(64/45) z/(1+z²)^2
 +(32/15) z/(1+z²) −(13/1260) z.

Arctan coefficient cancels. Endpoints are −4/105 at z=1 and 0 at z=√3. Hence

 K=(4/105)Γ(9/2)=√π/4>0.                                 (11)

These are exact elementary rational integrations, not Monte Carlo estimates.

## 6. What vanishing or symmetry does and does not force

The centered Fierz identity and exact F=O(S) enforce missing numerator j=0,1. Signed r parity eliminates quarter-step powers; signed t parity eliminates logs at odd half-index. They do not eliminate (8) or (10). A local Wilson action source itself meets F=O(S), all lattice/center symmetries and even quadratic curvature structure, yet its normalized next half coefficient is rigorously nonzero at fixed N=8. Thus these properties alone do not force zero. The *specific* centered Fierz source may have further cancellations (e.g. a Ward identity imposing precise relationships among f6, f12, f4P6 and scalar M2), but none follows from its vanishing order or known chirality alone. Current result is exact finite arithmetic/residue target for deciding that coefficient, not evaluation of its sign.

An extra leading-positivity observation may help choose profiles: from exact quaternionic reality D Jspin=Jspin bar D and C commuting Jspin, each centered spin cross block q,r is quaternionic-real; transpose preserves this structure. Thus det(q−r^T)≥0 for each color pair, strict when nonzero. The fixed-gauge axial singleton linear response at identity vanishes by global color gauge invariance, and its constant-link quadratic response vanishes by translation and inversion h→−h with axial vector odd; hence no singleton term appears in either leading normal-linear or harmonic-quadratic Bcall log-saddle coefficient. The leading b2^F is therefore nonnegative sum of determinant squares of quaternionic mismatch. The explicit nonzero axial momentum response in prior neutral note §5 at p=(π,π,π,π/2) is analytic/gapped in p and remains nonzero for sufficiently close AP modes, available on sufficiently large even equal extents. Its quadratic constant-link position-space spin mismatch is odd in separation (full inversion with γ5 on spin, even degree2 in h) and hence zero at coincident site, so inverse Fourier nonzero occurs at some separated pair. Real rank-one saddle h1∥n and h2 transverse tests precisely that commutator; open angular/Gaussian set gives strict positive contribution. This proves b2^F>0 for an appropriate N-dependent separated test (if needed add another separated pair with nonzero free M0 using a nonnegative finite profile sum; M0 itself nonnegative by quaternionic det q). It does not prove nonzero for every separation or all N, nor sign of (10). Axial singleton at higher orders need not vanish; they must be retained in (4),(5).

No cutoff-uniform estimates or physical continuum supersymmetry action here. The fixed finite AP regulator does not have an exact global constant-spinor SUSY Ward identity. The genuine next half of the raw protected ratio is reduced to (10), not inferred from the local plaquette counterexample or known physical twist Q1.
