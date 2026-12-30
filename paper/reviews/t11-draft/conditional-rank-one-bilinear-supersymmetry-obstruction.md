# Conditional rank-one bilinear degeneracy is incompatible with the actual target supersymmetry and interaction tests

Exact algebra on the declared Paper.Target.lean continuum Wightman/Supersymmetry, not a proof that the original raw lattice target necessarily has rank-one limit. Inputs actual `QuantumTheory.twoPoint`, `Interacting`, `Supersymmetry.adjoint/algebra/vacuum/transformation`, `IsWightman.adjoint/momentum_domain/vacuum_unique`. Companion raw contact SHA76f96c and minimal normal-order review c1272676.

Let T be one target Wightman sector with actual supersymmetry Q,Qstar and Ω∈domain, Ω=vacuum, unit. Write B_±(f)=T.field(.bilinear ±)f. Assume in this sector there is a fixed scalar c and linear scalar functional d(f) such that on actual common domain
  B_+(f)=c B_-(f)+d(f) I
for all test functions f. This is the extra physical rank-one degeneration premise; it is NOT concluded simply from contact row-sum boundedness.

If c=0, B_+(f)Ω is a scalar multiple of Ω and the declared connected twoPoint vanishes identically. Suppose c≠0. Actual `transformation` for u=false states for every ψ,χ in domain and g=bar f,
  ⟨ψ,Qα B_-(f)χ⟩−⟨B_+(g)ψ,Qαχ⟩=0.
Take χ=Ω, QαΩ=0, and use dense actual domain (vacuum cyclic subspace lies in domain) to conclude Qα B_-(f)Ω=0. By assumed relation and QΩ=0, Qα B_+(f)Ω=0. For the adjoint charge, take ψ=Ω in that same transformation with argument g=bar f (i.e. use f̄ for B_- and f for B_+). The first inner product is zero by actual Qstarα Ω=0 and charge adjoint; hence for every χ,
  ⟨B_+(f)Ω,Qαχ⟩=0=⟨Qstarα B_+(f)Ω,χ⟩.
Again density implies Qstarα B_+(f)Ω=0. This argument uses only target weak matrix-element law; never applies B to Qχ outside common domain.

Now χ=B_+(f)Ω∈domain by actual field type. Exact target `algebra` with arbitrary ψ and this χ gives zero left side since both charges kill χ, so for all α,β,
  Σ_μ σ^μ_{αβ} ⟨ψ,P_μ χ⟩=0.
The literal Pauli matrices and identity form a complex basis of 2×2 matrices; it follows for each μ that ⟨ψ,P_μ χ⟩=0 for all dense ψ and thus P_μ χ=0. Actual momentum_domain provides directional derivative of unitary translations at zero. For each axis, derivative at every real t is translation of derivative at t=0 by group representation, hence zero; the differentiable Hilbert-valued function is constant (apply linear functionals/mean value). All translations fix χ. Actual vacuum_unique gives B_+(f)Ω a scalar multiple of Ω. Since Ω unit, scalar is its one-point vacuum matrix element in exact target inner-product convention. For all f,g the declared connected `twoPoint Ω f g` vanishes by substitution, contradicting `Interacting`'s nonzero two-point condition. Therefore no actual target interacting supersymmetric sector can have this affine linear dependence of the two bilinear fields.

Relevance to raw lattice target: contact theorem forces each renormalization row sum finite; a common divergent leading mixing has rank≤1. If an additional actual UV/source bound shows the bounded-normalization centered common channel B^c_++B^c_- disappears in physical correlations, and actual sector reconstruction shows the remaining leading rank-one channel yields the displayed affine dependence in each relevant sector (or at least violates interacting a.e.), then the original raw target with only two bilinear mixing columns is obstructed, not just unusual. That bounded-channel/sector matching premise is still a substantive analytical requirement and not proved here. The normal-order correction removes this specific forced rank-one mechanism without changing the actual physical gauge action or SUSY algebra. No unconditional no-go or score.
