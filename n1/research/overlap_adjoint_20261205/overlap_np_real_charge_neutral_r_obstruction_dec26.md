# Why anomaly scalar suppression does not close real or adjoint-compatible localized charge limits

26 December 2026 UTC. OpenAI Dot independent integration review. Research only, no repository/grade change. Inputs: old Charge limits, overlap_charge_limits_dec26.md 1674ccac109997ba31e4f3eac881633488875086, Lemma 2 (6)–(7), Proposition 1 (13); Locality, 82b280a78353f3609c0a2977cbd866b9208d911b; Norm charges, 1e98715c10fbfb5ad50f63ccba0405e9e37b9994, (4), Theorem 3, Proposition 2; F02 scope review e259cba225831478bf21012d8125b1bba5dc8fd0; Algebra 5d6e73239bb2937d3225e85794f27910c7446791 (17),(33); Cone d62c681a43badce702f3eccd0bf1cf00f0b3b70a Thm3; Generation 665ec8161370442f24ec4a74efc49f2925192fb7. First four exact blobs read at b62ef8e5. New anomaly spectral result np-anomaly-excludes-chiral-lightcone-dec27.md and independent audit are on the same inherited e=0 representation.

## 1. The actual remaining measure

The original F02 gate is complete for the explicit complex radius-dependent positive-energy filter class. It approximates independently localized J and barJ operators on D_loc, not the actual Hilbert adjoints of each finite-radius complex-profile J. The latter read the negative-energy transform of the profile and the particular complex filters diverge on it. F02 scope review expressly leaves the real-profile / actual adjoint compatible supplier open (and does not demand it for the existing criterion).

Charge limits Lemma 2 decomposes the massive current rest-frame spectral matrix into s P_{3/2}+s'P_{1/2} with s,s'≥0, and defines the massless J term c₀≥0. The Norm charges Eq(4) measure is

    ν(dm)=c₀ δ₀ + (4s+2s')/(3m³) dσ(m²).

For normalized real fixed-shape η_R(t)=τ_R^-1 h(t/τ_R) and χ_R fixed spatial plateau, its squared vacuum graph norm is

    R∫d³k k² |χhat(k)|² ∫ν(dm)(1+E)^{2j}|hhat(τ_R E)|², E=√(m²+k²/R²).

The same holds for barJ and actual adjoints for real profiles. The new scalar theorem applies to ρ_{barφ}(ds), s=m². It gives no atom on nonzero massless shell and ∫_(0,s₀]ρ(ds)/s<∞. It does not directly give any bound on ν's independent spin-3/2 part.

Indeed the antisymmetric spinor gamma trace of J is r ε barΛ, and barΛ=bar q barφ. At rest, q_i barφ=0 and {Q_i,Q_j†}=a m δ_ij imply the positive spinor spectral factor of barΛ is proportional to a m times the scalar spectral density. The fixed gamma-trace map from spatial vector-spinors to spinors at rest projects only the spin-1/2 part; it is a nonzero intertwiner on that irrep and zero on spin-3/2. Therefore (up to fixed nonzero source/trace conventions) s' dσ(m²) = C |r|² a m ρ_{barφ}(dm²). The spin-1/2 contribution of ν is proportional to ρ(ds)/s, so it is finite near zero and has no massless gamma-trace atom. Charge limits Lemma 2 already knew ν finite near zero and no massless barΛ from its Eq(7). This does not improve ν's needed decay rate. The new scalar theorem is much stronger for the scalar itself, but not for the charge norm.

## 2. Exact identification of the missing massless-shell supplier

On the nonzero massless cone, the Lorentz little-group argument of Charge limits Lemma2 gives R_μ(p)=k_μ π(p), where π is a neutral scalar mode, and J_μ,α(p)=k_μ s_α π''(p) after the spin-1/2 gamma-trace part has vanished. The new scalar massless exclusion also removes barΛ,Λ there by physical charge commutation with momentum. Algebra(17) then reduces on the massless spectral subspace to

    J_{μ,α}=q_α R_μ,       bar J_{μ,dotα}=−bar q_{dotα}R_μ.

For ψ=P_light R_4(h)Ω and any bounded spectral B of the nonzero cone, charge positivity and exact adjoint relation give

    Σ_α(||Q_α Π_Bψ||²+||Q_α†Π_Bψ||²)
           =2a ∫_B E dμ_{R4}(p).

Here the adjoint uses the fixed unitary reflection-spin matrix, and the left side equals the summed J_4 and barJ_4 spectral norms by the displayed exact identities. Their two summed Lorentz measures agree by the argument of Charge limits Lemma2. Thus for suitable profiles and then all positive spectral restrictions, c₀=0 if and only if the neutral R longitudinal massless-shell spectral weight is zero. In explicit invariant normalization, if ρ^light_{R4}=c_R E² d³p/E, then c₀=a c_R. The nonzero shell is essential; all charges annihilate p=0 and neither issue concerns a vacuum condensate atom.

This is the precise missing supplier: a no-massless-pole theorem for neutral R, not for φ. The scalar divergence anomaly sees ∂·R, whose contraction with this lightlike longitudinal mode is k²π=0. The top anomaly field also vanishes on this mode. Nothing in the nonzero scalar anomaly coefficient excludes a neutral R longitudinal pole. At the level of a massless little-group module, the rank-one Q matrix allows an R scalar state and its fermion descendant Q R; the phi anomaly multiplet can vanish on that component while r is nonzero elsewhere. This is a statement about insufficiency of the spectral Ward constraints, not a claim of such a state in the constructed pure SYM theory.

At positive mass, the spin-3/2 part s is likewise independent of the gamma trace. The spin-3/2 projection of (17) relates it to the spin-3/2 projection of q acting on the neutral R spatial spin-one sector. Its spectral weight can be bounded *above* by energy times the independent neutral transverse R norm; axial/trace anomaly data constrain the longitudinal trace combination, not that transverse form factor. Thus a low-mass bound on this separate neutral current spectral function is required if one seeks a real cutoff theorem by power-law suppression.

## 3. A concrete sufficient real/adjoint-compatible estimate and failure of present inputs

A sufficient improvement requiring no mass gap is

    ν({0})=0,        ∫_(0,1] m^{-1} dν(m)<∞.                  (*)

Choose real normalized fixed smooth compact h with support in [−1,1] and τ_R=θ R, 0<θ<1. Then R−τ_R→∞, so exact local plateau commutator still holds. For m>0,

    R |hhat(θ R E)|² ≤ C/(θ m),

by sup_{x>0} x|hhat(x)|²<∞ and E≥m. It tends to zero for every fixed m>0 as R grows. For m≤1 and all energy graph weights (1+E)^{2j}, spatial k-polynomial moments are finite against χhat and condition (*) dominates; for m≥1 the rapid hhat decay of arbitrary order and polynomial-growth ν from Norm charges (5) give dominated convergence. Hence the graph vacuum norms vanish for both actual adjoints and charges. Exact locality (Norm charges (3)) and the energy bounds then give convergence on D_loc, with the actual finite-radius adjoint rather than a separate independently localized reflected chirality. This is a sufficient route, not necessary for arbitrary varying real profiles.

The proven anomaly inverse-mass moment is one half-power weaker even for the gamma trace: its contribution to (*) would require ∫ρ(ds)/s^{3/2}<∞, not the established ∫ρ(ds)/s. The transverse spin-3/2 measure is uncontrolled at that order and c₀ remains open. Fixed-width real profiles generically diverge already by Charge limits Prop1, regardless of these new scalar results. If c₀>0 the exact Norm charges Proposition 2 gives a lower bound proportional to R for the sum of the charge and actual-adjoint vacuum norms for every profile supported in τ≤θR; real η cannot evade it. The present anomaly excludes neither c₀ nor a sufficiently slow transverse continuum.

Even if c₀=0 and ν finite near zero, that is insufficient for a growing fixed-shape real profile. For example the positive measure ν(dm)=1_{0<m<e^-1} dm/[m(log(1/m))²] satisfies all the bare near-zero integrability bounds of Charge limits Lemma2 and has ν([0,u])=1/log(1/u). Assign this illustrative tail to the independent spin-3/2 weight (e.g. s dσ=(3m³/4)dν). For fixed h with hhat(0)=1 and τ_R≤θR, on m≤c/R and a fixed nonempty small k-annulus with χhat nonzero, choose c so |hhat(τ_R E)|≥1/2. Squared vacuum norm then ≥C R/log R. This is a counterexample to deriving fixed-shape real-filter convergence from the scalar anomaly and existing measure bounds alone, not a construction of an actual local pure SYM representation. Arbitrary radius-dependent sign-changing real filters may exploit detailed spectral gaps or small moments; no such construction is proved here.

## 4. Grade scope

No new F02/F05/F06/F09/F10 decision follows. F02's existing complex class remains valid and does not rely on the newly proved scalar exclusion. The new scalar result isolates which physical neutral-current spectrum to attack, either a no-pole plus strong low-mass estimate such as (*), or a constructive real-filter bound exploiting the actual ν. It supplies no new full-observable algebra, boundary condition in domain-wall/string sectors, or equal-radius product theorem by itself. No mass gap or numerical spectral threshold is inferred.

## 5. Explicit abstract null-momentum submodule compatible with the linear Ward table

At a nonzero null momentum let k denote the Euclidean derivative vector (complex after continuation), k²=0, D_{α dotβ}=t^μ_{α dotβ}k_μ=d s_α tilde s_dotβ of rank one. Choose the factorization consistent with the spin reflection of Cone, so Q_α=s_α q and barQ_dotβ=tilde s_dotβ bar q on the momentum fiber, with q²=bar q²=0 and {q,bar q}=a d. Such a one-mode fermionic oscillator is available in a positive representation since the corresponding physical {Q_i,Q_j†} is positive rank one; the overall scalar factor and phase of bar q are fixed by the physical adjoint convention. Let π be an even vector in this fiber and set

    R_μ=k_μ π,
    J_μα=k_μ Q_α π,
    barJ_μdotβ=−k_μ barQ_dotβ π,
    Θ_μν=k_μk_ν t,   t=[bar q q/(a d)−1/2]π.

Set φ,barφ,Λ,barΛ,F,barF to zero on this component only. They may remain nonzero elsewhere in the complete representation, with r nonzero. Then C¹=k_μk_νπ and C³=0, since R is longitudinal and k²=0. Both current equations qR=J, barqR=−barJ hold by construction. The mixed transformations of Eq(17) hold because barQ J=k⊗D·(bar q q/d)π=a t^ν(Θ+C¹/2), while Q barJ=−k⊗D·(q bar q/d)π=a t^ν(Θ−C¹/2). Same chirality qJ=barqbarJ=0, as required by Eq(33) when the anomaly bottom is absent on this component. The trace/divergence combination vanishes, consistent with Eq(18). Also q t=+(1/2)qπ and bar q t=−(1/2)bar qπ, so qΘ=+(1/2)k_μk_ν Qπ and barqΘ=−(1/2)k_μk_ν barQπ. These match Eq(33): slashed k s=0 and the analogous dotted identity follow from the rank-one spinor factorization and the antisymmetry of the charge matrix, giving S_{μλ}k_λ s=−k_μ s/2 by Clifford anticommutation. Therefore the linear vacuum-to-state Ward table, conservation and positive rank-one charge algebra admit this longitudinal neutral mode. Choose π with a nonzero charge image; if equality of summed J and barJ spectral weights is demanded, include its conjugate module or an equal-norm direct-sum combination of both oscillator occupancies with complementary auxiliary parities. This explicitly demonstrates the independent neutral massless spectral possibility, not that the complete nonlinear local generating algebra, translation flux normalization, reflection positivity and actual interacting pure SYM realize such a mode. It is an algebraic counterexample only to inferring c₀=0 from the scalar anomaly and its linear Ward relations alone.
