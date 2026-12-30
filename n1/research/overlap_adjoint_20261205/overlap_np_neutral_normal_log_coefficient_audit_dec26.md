# Independent audit of the 72/π⁶ neutral normal Gaussian logarithm

26 December UTC, independent Dot NP lane. Read overlap_np_toron_neutral_volume_suppression_dec26.md §§1–4 and upstream overlap_np_toron_neutral_fierz_harmonic_response_dec26.md §4 and raw Fierz bridge. ACCEPT the stated leading coefficient for the explicit iterated β-first, then mesoscopic d,N Gaussian response under the exact vertex and source normalization in those notes. This does not address the actual diagonal β_N∼log N limit, physical coupling ratio, or spin2 κ.

## 1. Endpoint gamma algebra and interference sign

Use r=−d e4 and p=q+k, with p,q AP and k periodic. The exact vertex is R1μ(p,q)=−D0^-1(p) D1μ(p,q) D0^-1(q), with D1μ=Γ[H1μ−S0(p)H1μS0(q)]/[2(ωp+ωq)] and H1=ΓBμ. At p,q→0, Bμ=[(γμ−I)e^{iqμ}+(γμ+I)e^{-ipμ}]/2→γμ; H0/ω→−Γ. Since Γγμ anticommutes with Γ, the numerator H1−(−Γ)H1(−Γ)→2Γγμ and denominator 2(ωp+ωq)→4, so D1→γμ/2. The exact free overlap inverse has D0^-1(p)=I−iγ·sin p/(ω+m)=−2i γ·p/p²+I+O(|p|). The O term and its directional derivatives obey the symbol bounds. Consequently the leading pseudovector coefficient wσμ=−tr(ΓγσR1μ)/4 is

 wσμ(p,q)=2 ε_{ρμτσ} pρ qτ/(p²q²)+lower singularity.

Indeed −(−2i)^2/2=+2, and for distinct indices donor Γ=γ1γ2γ3γ4 gives γρ γμ γτ=ε_{ρμτσ} Γγσ; (Γγσ)^2=−I fixes the projection sign. With p=q+k, pρqτ inside ε reduces to kρqτ. Near q=0 the pole is 2 ε_{ρμτσ}kρ qτ/(κ²q²). Near p=0 use q=p−k, so −ε_{ρμτσ}pρ kτ=+ε_{ρμτσ}kρ pτ by interchanging ρ,τ. Therefore BOTH endpoint poles have the same tensor and sign in their own momentum variable. In b(k;−d e4), the second endpoint p generates the phase e^{+ik4d}, not a complex conjugate or an additional relative minus.

The inverse Fourier of (p²)^−1 is (4π²|x|²)^−1 as a distribution off origin. With e^−iq4 d and d>0, ∫ q4 e^−iq4d/q² = i ∂_d[(4π²d²)^−1] = −i/(2π²d³). The leading endpoint sum is exactly

 b^lead_{σμ}(k;d)=−i ε_{ρμ4σ} kρ/(π² d³ κ²)(1+e^{ik4d}).

This verifies the phase as well as sign. Even if the interference cancels on momentum planes with k4d odd multiples of π, its squared average contains a nonzero constant part and oscillatory part, controlled below; one must not assume a pointwise lower bound on |1+e^{ik4d}|.

## 2. Uniform mesoscopic endpoint estimates

Choose a fixed smooth cutoff supported in |q|≤κ/3, equal one in |q|≤κ/4, and another around p=0; they are disjoint. Work at κ in [1/d,δ] for small fixed δ. The remaining region has both |q|,|p|≥cκ. Norms on the torus near poles use distance to the origin. All free H denominators are gapped: ω≥1, so D1(p,q) and its fixed derivatives are bounded, analytic locally. All singularities arise from D0^-1 factors.

At the q endpoint freeze the smooth left prefactor −D0^-1(p)D1(p,q) at p=k,q=0. Its size is O(κ^-1), first variation O(κ^-2 |q|) and order j derivatives O(κ^-1-j). Multiplying by the singular q inverse gives an order0 residual with |∂^j|≤C κ^-2 |q|^-j on this patch. The constant term I and O(q) in the free q inverse are also covered. The dyadic Fourier lemma extends unchanged to order0: shell λ contributes C κ^-2 λ^4 min(1,(dλ)^−M), M>4; sum λ≤κ gives C κ^-2 d^-4. No logarithmic loss appears. On the actual AP grid every pole neighborhood shell has λ≥c/N; below the lowest shell there are no samples, and the same sum is bounded uniformly. The frozen coefficient comparison to its small k leading term has error O(1), since D0^-1(k)=−2iγk/κ²+O(1), D1(k,0)=γμ/2+O(κ). The error times q pole has Fourier bound C d^-3 by order1 dyadic estimate, with the κ-dependent cutoff included.

The leading homogeneous qτ/q² cutoff at radius κ may be replaced at this nonzero physical separation by its full distribution transform: outside cutoff decompose into smooth dyadic shells λ≥cκ on R⁴, whose order1 Fourier bound after M≥4 integrations by parts is C d^-M λ^(3−M). Summing gives O(d^-4 κ^-1) at M=4, multiplied by pole coefficient κ^-1. On the AP grid, smooth shell Poisson alias with signed phases (−1)^(Σn) has bound C λ³ (1+Nλ|n|)^−M for n≠0 and d≤N/2. Sum alias vectors and λ≥1/N to get O(N^-3), missing continuum shells below 1/N also O(N^-3); multiply κ^-1. The cutoff derivatives carry the same scaled shell bounds at λ~κ. Since q+k is again on the AP grid, the p endpoint has the identical estimates and the exact e^{ik4d} phase.

In the bulk q,p≥cκ, on |q|~λ≥cκ their scales are comparable up to constants; R1 derivative bounds are O(λ^-2-j). Four discrete differences yield C d^-4 λ^-2 per shell; sum λ≥κ is C d^-4 κ^-2. Visit only finitely many torus patches off the small pole region. The endpoint remainders and bulk give precisely

 b_N=b^lead+O(d^-3+κ^-2 d^-4+κ^-1 N^-3),

uniform in the mesoscopic window on the actual grid. For large d and d/N→0 the two singular endpoint shells are well separated relative to AP grid spacing κN≥N/d→∞. No external assumption of absolute summability of the infinite spin image kernel is used.

## 3. Uniform low and high k estimates

The pre-projection vertex satisfies mixed derivative bound C_{ab} |p|^-1-a |q|^-1-b. The exact constant-link perturbation is the derivative of a pure-vector free inverse at zero gauge momentum, so its grade3 projection w(q,q)=0. For |q|≫κ, mean value in k and simultaneous q derivatives yields |∂_q^j w(q+k,q)|≤C_j κ |q|^-3-j. Near either endpoint of radius cκ, the bound is C κ^-1 |q_local|^-1-j. The dyadic Fourier bound therefore gives:
- κd≤1: endpoint sum ≤C κ²≤C κ/d; far bulk shells κλ^1 min(1,(dλ)^−M) sum ≤C κ/d.
- κd≥1: endpoint sum ≤C κ^-1 d^-3; bulk shells λ²(dλ)^−4 sum ≤C d^-4κ^-2≤C κ^-1d^-3.
The same estimates extend to κ bounded away from zero on the compact torus, with constants independent of N,d. At fixed κ>δ only the two separated endpoint singularities stem from free denominator; no extra cutoff singularity. This proves the claimed uniform b bound.

## 4. Angular and discrete logarithmic sum

The exact link covariance G(k) has continuum expansion P_perp(k)/κ²+O(κ^-1) with dμ=1−e^{ikμ} and λ=|d|². The leading b is transverse with respect to k, since ε_{ρμ4σ} kρ kμ=0. In the actual link phase convention any O(κ) midpoint rotation also only changes the O(κ^-1) covariance error. The tensor sum is

 Σ_{σ,μ}(Σρ ε_{ρμ4σ}kρ)^2 = 2 Σ_{i=1}^3 k_i².

The factor 192 in the normal Gaussian formula is fixed by the Fierz8, βg²=4 and SU2 color sum Σ_a ||ad t_a||²_HS=6 in native t=±iσ/2 normalization. Thus the leading mesoscopic contribution is

 (384/(π⁴ d⁶)) (1/N⁴) Σ_{1/d≤κ≤δ} |k_spatial|² κ^-6 [2+2cos(k4d)].

More precisely the **nonoscillatory sum without the factor 2** is

 (1/N⁴)Σ |k_spatial|² κ^-6 = (3/(32π²)) log d+O(1).

By isotropy θ angular mean Σ_{i=1}^3 θ_i²=3/4, S³ area=2π² and Fourier measure (2π)^−4. A smooth dyadic partition of unity on the radial interval gives this asymptotic rigorously: each shell's normalized lattice sum differs from its continuum integral by O((Nλ)^−M), M>4, using Fourier Poisson for the smooth order−4 symbol. Here λ≥c/d and N/d→∞; sum over dyadic scales is O(1) even under mere N≥2d. The few sharp boundary shells cost O(1) because the lattice count O((Nλ)^4) compensates order−4. For the cosine term, M finite differences in k4 give each smooth shell's sum O((dλ)^−M), because |e^{2π i d/N}−1|≥c d/N for integer 1≤d≤N/2; sum λ≥c/d gives O(1), including boundary shells without needing cancellation there. Thus no destructive oscillatory contribution at order log d, even when discrete phases vanish on many individual modes.

For the remainder, let B0=κ^-1 d^-3 and ε(k)=κ+(κd)^-1+(d/N)^3, so |b−b^lead|≤CB0 ε and |b^lead|≤CB0 everywhere (without dividing by its oscillatory factor). Inserting G error and the squared-product differences costs C d^-6 κ^-4(ε+ε²+κ). Summed over mesoscopic shells, the κ and (κd)^-1 terms give O(1), the uniform (d/N)^3 term gives O((d/N)^3 log d), and squares are bounded similarly. κ≤1/d and κ≥δ contributions are O(d^-6) by §3, since gauge covariance ≤C/κ² and lattice shell counts. Consequently

 C_norm,N(d)=(384/π⁴) × 2 × (3/(32π²)) d^-6 log d
              +O(d^-6[1+(d/N)^3 log d])
            = (72/π⁶) d^-6 log d+o(d^-6 log d).

The constants may depend on the fixed small δ but not d,N. This explicitly validates the coefficient and identifies the same ordinary logarithm even in the presence of endpoint phase interference.

## 5. Independent harmonic comparison

For the free L_N and P_N in the source note, near p=0:
 ω=1+O(p⁴), h=ω+m=|p|²/2+O(p⁴).
 c1c2 sin p4/(ωh²)=4p4/|p|⁴+order−1,
 sin p4/h=2p4/|p|²+order+1.
The sine transform of 1/p⁴ is computed by ∆(−log r/(8π²))=−1/(4π²r²) off origin. Hence ∫ sin(dp4) p4/p⁴ =+1/(8π²d), so L=1/(2π²d); P has the displayed minus sign and leading −1/(π²d³). Differentiating a smooth cutoff distributes harmless local remainder, and dyadic high shells plus order−1/order+1 give O(d^-3), O(d^-5) respectively. The lowest AP mesh and Poisson aliases give O(N^-1), O(N^-3). The order+1 remainder is even more regular than order0; the dyadic estimate extends by the same argument. Therefore

 L_N=(2π²d)^−1[1+O(d^-2+d/N)],
 P_N=−(π²d³)^−1[1+O(d^-2+(d/N)^3)].

The exact harmonic raw contribution 48 L_N²/N⁴ then gives ratio to normal C_norm ∼(π²/6)(d/N)^4/log d and the harmonic ratio correction 4 L²/(N⁴ P²)∼(d/N)^4. The comparison is rigorous for these explicit finite Gaussian coefficients as d→∞, d/N→0. A finite β log-saddle estimate is still not uniform in N; the ordinary normal term's log d makes higher-order resummation essential if β∼log N. No inference to physical qO or gamma-trace anomaly normalization follows.
