# Exact universal half-power ratio and its volume dilution at fixed-geometry coefficient level

December 27, 2026. Research-only. Inputs overlap_np_toron_local_plaquette_half_power_dec26.md (vacuum angular residue, finite Fourier density derivative α), overlap_np_toron_local_half_power_large_N_sign_dec26.md (AP versus periodic Green sum asymptotic), overlap_np_toron_mellin_half_power_audit_dec26.md (homogeneous trace deficit). Same fixed even equal extents N and V=N⁴, actual AP SU2 half-overlap positive law. Central log-Coulomb coordinates h=iσ·vector, P4=c e2 with c=2. Result: exact finite-N a1^Z/b0 formula and large-N asymptotic of this coefficient ratio. No uniform β remainder or simultaneous β~log N limit, no continuum or κ conclusion.

## 1. Leading and first-half central residues from squared singular values

For h as real 3×4 matrix, let x≥y≥z≥0 denote ordered squared singular values, e1=x+y+z, e2=xy+xz+yz, e3=xyz. Lebesgue measure after angular group integration is C_sv Δ(x,y,z) dxdydz, Δ=(x−y)(x−z)(y−z), as proved previously. C_sv>0 fixed geometry-independent Euclidean angular constant. Write vacuum leading reduced central Gaussian amplitude c_0(h)=c00+α |h|²+…, including actual normal determinant, Pf, Haar and collar. For each center c00>0.

The leading log coefficient b0^center depends only on c00 and homogeneous P4. Under λ=(cβ)^−1/2 (x,y,z), volume and Vandermonde together contribute (cβ)^−3. Put y=a/x, z=b/x, 0≤b≤a≤x². The integral with amplitude one is

  ∫ dx/x G(x),   G(x)=∫_{0≤b≤a≤x²}(a−b)e^{−a−b−ab/x²}
                  (1−a/x²)(1−b/x²) da db.

Here G(x)=O(x⁶) as x→0 and G(x)→g∞=∫_{a≥b≥0}(a−b)e^-a-b da db=1/2 as x→∞, deficit O(x^-2) by the same moment bound as trace insertion. A fixed smooth cutoff in pre-rescaling h gives x cutoff of order √(cβ); replacing with a smooth largest-singular cutoff is legitimate as previous proof. Thus the coefficient of logβ is (1/2)(1/2)=1/4:

  b0^center = c00 C_sv c^-3 /4.                               (1)

For first-half coefficient use the angular formula already proved with s*=7/2:

  a1^center=Γ(7/2)/4 [(α+7c00/(9N²)) I0 − (7c00/(6N²)) I1],
  I0=FP∫ P4^-7/2 dω,   I1=∫ P4^-7/2 e3/e2 dω.

The first angular residue is exactly the homogeneous trace-insertion half coefficient; previous argument yields

  Γ(7/2) I0/4 = − C_sv c^-7/2 D,
  D=∫_0^∞ (1/2−F(x)) dx>0,

where F(x)=∫_{0≤b≤a≤x²}(a−b)e^-a-b-ab/x²
(1+(a+b)/x²)(1−a/x²)(1−b/x²) da db.
The second angular term is absolutely convergent; polar homogeneity (e3/e2 degree2 in h) gives

  Γ(7/2) I1/4 = C_sv c^-7/2 J,
  J=∫_{x≥y≥z≥0} Δ(x,y,z)e^-e2 e3/e2 dxdydz>0.

All centers have the same transported ratio α/c00; compact regular-flat region supplies only integer powers and no leading log. Hence sum of 16 central contributions cancels common density/angle factor in the ratio, giving the exact finite-N coefficient identity

  a1^Z/b0 = −4 c^-1/2 [(α/c00+7/(9N²)) D + 7J/(6N²)].        (2)

## 2. Evaluate D exactly

The deficit integrand is nonnegative and absolutely integrable by prior proof, so Tonelli permits exchanging x with a,b:

  D=∫_{a≥b≥0}(a−b)e^-a-b [√a+∫_{√a}^∞(1−P e^-ab/x²)dx] da db,

where P=(1+(a+b)/x²)(1−a/x²)(1−b/x²). Set b=a t, 0≤t≤1, x=√a r inside the inner bracket, r≥1, and integrate a. With A=1+t, B=1+t+t², s=7/2,

  D=Γ(s)∫_0^1 (1−t)[A^-s+∫_1^∞(A^-s−P_t(r)(A+t/r²)^-s) dr]dt,
  P_t(r)=1−B/r⁴+tA/r⁶.

Put u=1/r and g(u)=(1−B u⁴+tA u⁶)(A+t u²)^-s. The bracket becomes A^-s+∫_0^1(A^-s−g(u))/u² du. Integration by parts is justified by the O(u²) near-zero difference; g(1)=0 and g(0)=A^-s, so the bracket equals −∫_0^1 g'(u)/u du, with

 −g'(u)/u=(4B u²−6tA u⁴)(A+t u²)^-7/2
             +7t(1−B u⁴+tA u⁶)(A+t u²)^-9/2.

For each term use v=u/sqrt(A+t u²), upper v*=1/sqrt(1+2t). General identity

 ∫_0^1 u^{2k}(A+t u²)^-s du
   = A^{k−s+1/2} ∫_0^{v*} v^{2k}(1−t v²)^{s−k−3/2} dv.

All exponents here integers≥0. Evaluating, the bracket is
  7t/A⁴ v*
  +[4B/(3A²)−7t²/A⁴] v*³
  +[−11 B t/(5A²)−6t/5+21t³/(5A⁴)] v*⁵
  +[−t⁴/A⁴+B t²/A²+t²] v*⁷.

Then z=sqrt(1+2t), dt=z dz, t=(z²−1)/2. Multiplying by (1−t), the rational integrand becomes

  R_D(z)=1/15[−1−27/z²+32/(1+z²)−256/(1+z²)^2
                          +1536/(1+z²)^3−1536/(1+z²)^4].

An explicit primitive is

  P_D(z)=1/15[−z+27/z−32z/(1+z²)+64z/(1+z²)^2−256z/(1+z²)^3].

Its endpoints P_D(1)=−2/5 and P_D(√3)=0. Hence

  D=(2/5)Γ(7/2)=3√π/4.                                   (3)

## 3. Evaluate J exactly

Since e2>0 in the interior, e^-e2/e2=∫_1∞ e^-τ e2 dτ. Positive integrals allow Tonelli. Rescaling squared singular values by τ^-1/2 gives Jacobian/Vandermonde τ^-3 and e3 factor τ^-3/2. Thus

  J=(2/7)∫_{x≥y≥z≥0} Δ xyz e^-e2 dxdydz.

Again y=a/x,z=b/x, b=a t; set x=√a/u, u∈(0,1], so dx/x²=−du/√a. Now Δ xyz factor produces a^{7/2} after substitution, and integrating a gives Γ(9/2). Since (2/7)Γ(9/2)=Γ(7/2),

  J=Γ(7/2) ∫_0^1 t(1−t)∫_0^1
       (1−u²)(1−t u²)(1+t+t u²)^−9/2 du dt.

Use the same v substitution. The inner bracket equals

 A^-4[v*−t v*³+(3/5)t²v*⁵−(1/7)t³v*⁷]
       −v*³/(3A²)+(3t/(5A²))v*⁵−(2t²/(7A²))v*⁷.

Set z=sqrt(1+2t). Multiplying by t(1−t) dt gives rational integrand

  R_J(z)=1/420[−108/z⁴−84/z²+128/(1+z²)−1024/(1+z²)^2
                              +6144/(1+z²)^3−6144/(1+z²)^4],

primitive

  P_J(z)=1/420[36/z³+84/z−128z/(1+z²)+256z/(1+z²)^2−1024z/(1+z²)^3].

Endpoints P_J(1)=−8/420, P_J(√3)=0. Thus

  J=(2/105)Γ(7/2)=√π/28.                                 (4)

These reductions are elementary real integrals; all denominators positive on the domains. D and J are universal geometric constants of the four-vector commuting potential.

## 4. Exact ratio and universal large-N coefficient

Insert α/c00=(−1/3+4 Δ_N)/N² from the actual Fourier gauge quotient and Pf prefactor proof. Since c=2 on equal extents, (2)–(4) simplify to

  a1^Z/b0 = −6√(2π) (Δ_N+1/8)/N².                        (5)

This identity is for each fixed even equal extent, subject to the already-audited source and amplitude construction. It sharpens the sufficient sign criterion to Δ_N>−1/8 for negative a1. N=8 exact interval Δ_8∈(0.43,0.44) confirms strict negative sign. It does not assert anything about the β-independent coefficient a0^Z.

The independent heat sum proof gives
 Δ_N/N²→C_*=(1/(4π²))∫_0∞(1−θ4(T)^4)dT.
One can evaluate the universal integral exactly using classical Jacobi four-square theorem r4(n)=8∑_{d|n,4∤d}d. For Re s>2,

 S_alt(s)=Σ_{n≥1}(−1)^n r4(n)n^-s
  =8ζ(s)ζ(s−1)[1−4^{1−s}−2(1−2^−s)(1−2^{1−s})]
  =−8ζ(s)ζ(s−1)(1−2^{1−s})(1−2^{2−s}).

Indeed all n Dirichlet series follows by divisor sum, odd n series by removing the 2 Euler factors; alternating = all minus twice odd. By the θ4 Fourier series each lattice sum sign equals (−1)^(Σ k_i²), so θ4(T)^4−1=Σ (−1)^n r4(n)e^-Tn. Its Mellin integral converges for Re s>0 because θ4^4→0 as T↓0 and decays to one exponentially at infinity. Continuation of the Re s>2 identity therefore gives at s=1: S_alt(1)=−4 ln 2 (use ζ(s) pole, ζ(0)=−1/2, first factor ∼(s−1)ln2, second factor −1). Hence

  C_* = −S_alt(1)/(4π²)=ln2/π².                           (6)

Combining (5),(6),

  a1^Z/b0 → −6√2 ln2/π^{3/2},
  a1^Z/(V b0) = −[6√2 ln2/π^{3/2}+o(1)] N^-4.           (7)

This is a finite, nonzero negative global partition coefficient ratio and a strictly volume-diluted local coefficient. For the exact mean elementary plaquette theorem, the coefficient of β^-3/2/logβ after subtraction of its exact leading rational log term is a1^Z/(12 V b0), hence

  local half-power coefficient = −[ln2/(√2 π^{3/2})+o(1)]/V.

All factors refer to β=4/g²; converting to bare g introduces the corresponding fixed constants and log conversion. This is not a statement that no odd powers survive at moving β: the coefficients of lower inverse logs, the β-range for the fixed-N expansion, the relative remainder and higher coefficients may all grow with N. No exchange of β-first with cutoff/volume limits has been made. The result quantifies precisely why a spectacular finite-volume toron nonanalyticity need not directly imply a finite nonzero continuum local quantum correction. The raw protected neutral Fierz ratio and physical normalized SUSY Q action are independent readers whose same-source large-N control is still required.
