# B08.5: exact native finite-rank AP pressure and magnetic width phase fixture
December 5, 2026. Original admitted AP overlap gauge field, true root-average P and positive width α=(b c_b)^−1, c_b=(1−b^−1)/2, b=3^j. No assumption about probability of the exhibited fields, and no ambient signed conclusion.

## Native free finite-rank pressure at terminal size M=N/b
On the spatial zero sector with flat neutral links the exact massless contact-stripped temporal operator S=D⁻¹−I=iK has symbol −iγ₄ cot(p/2). Restrict N to even and M to a fixed positive multiple of 6. At coarse spatial momentum zero the spatial aliases except the zero alias vanish by the actual block-average Fourier weights. For the temporal AP coarse k=(2n+1)π/M the aliases p_j=(k+2πj)/b have weights w_j=sin²(k/2)/(b²sin²(p_j/2)). The exact trigonometric identity Σ_j csc²(x+jπ/b)=b²csc²(bx), differentiated, yields Σ_j w_j cot(p_j/2)=b cot(k/2). Thus K_P on this block has the exact symbol −bγ₄ cot(k/2), not just a lower estimate.

With flat SU(2) links all colors give the same result. The pressure ratio p̂_(v,P)/p_D is therefore at least ∏_(k AP)[1+v²b²cot²(k/2)]³, spending only the coarse spatial zero block; its spin/color multiplicity is 12 at each k. For any one k and v≥u at the natural u=α/(1+α)=2/(b+1), even the first factor alone gives u[p̂_(v,P)/p_D]/v²≥c_M b. Thus a uniform pointwise small finite-rank pressure certificate with vanishing absolute error cannot hold on these legitimate flat fields. It does not give a lower bound on the interacting integrated pressure (the flat field need not have comparable probability), nor an error lower bound on the original physical rows.

## Actual nonzero literal static Cartan clover
At spatial plane 12 put θ=2π/N² and fundamental U(1) links embedded using σ₃:
 U₁(x)=exp(−iθ x₂ σ₃),
 U₂(x)=I except at x₂=N−1, where U₂(x)=exp(iθ N x₁ σ₃).
All links in directions 3 and 4 are I. The standard positively oriented 12 plaquette has exactly exp(iθσ₃) at every site, including the wrap by quantization; all other plaquettes are I. This is admitted for sufficiently large N and has genuinely nonzero original literal magnetic clover in the uniform neutral color. The adjoint neutral fine links and all retained root transports are exactly free, so the true field's original clover–gluino row uses the neutral free propagator. The uniform spatial sum gives precisely the zero spatial momentum. The nonzero bivector multiplier L_B=const·γ₁γ₂ commutes with γ₄, with L_B†γ₄L_B proportional to γ₄ by a strictly positive scalar. Hence the original signed γ₄-trace c2 reduces to the temporal pair below with the same nonzero ordered prefactor; both the value and its comparison are multiplied by that same prefactor. The electric T_4 reader is zero on this static field.

The complete original Pf does not vanish, irrespective of the charged colors: with U₄=I and static spatial links, Fourier in actual AP p, W(p)=γ₄(H'+i sin p), H'=γ₄(W_s−cos p) Hermitian by the usual Wilson γ₄ adjoint. The true polar unitary is γ₄(H'+i sin p)/sqrt(H'²+sin²p). If an exact zero of D existed, its eigenvector would satisfy (H'+i sin p)/sqrt(H'²+sin²p) ψ=−γ₄ψ. Its imaginary quadratic form on the left is definite and nonzero since sin p≠0 for even AP N, whereas the right is Hermitian. Thus D is invertible and p_D has the actual positive orientation. The positive width body is also nonzero by accretivity.

## Exact fine literal clock and temporal block phase
Suppress the common spin factor γ₄. The real S temporal kernel C_N(x,z)=sign(x−z) on a single AP fundamental interval has symbol −i cot(p/2); it is extended antiperiodically, never periodically. The normalized root average Q with Q_{i,x}=b^−1/2 on block i has Q C_N Qᵀ=b C_M. The mixed row x=b i+(b−1)/2+δ is √b times the i-th row of C_M+cI, c=2δ/b. The conjugate mixed column at an endpoint with the same δ uses C_M−cI (the sign follows from real skew C_N). For the separated fine clock t=b s and same in-block δ, combine this exact identity with the odd, contact-restored width response. Writing y=u b gives
  C_width(x,z)=(1−y² c²)[C_M(I−y² C_M²)⁻¹]_{i,j}, i−j=s, 0<s<M.
This uses the literal fine pair, not a substitution of its endpoints by an averaged probe; the source-restored comparator applies exactly as in the previous private note. It is uncut here; if a spectral cutoff is added to both endpoints the displayed zeros need not survive. It retains the original c2 clock t=N/3 by choosing s=M/3.

The coarse sine kernel is
  f_y(k)=cot(k/2)/(1+y²cot²(k/2))
        =sin k/[(1+y²)−(1−y²)cos k].
Set ρ=(1−y)/(1+y); then f_y(k)=2/(1+y)² Σ_(n≥1)ρ^(n−1)sin(nk). Summing over the literal AP k yields the two-arc real coefficient
  [C_M(I−y² C_M²)⁻¹]_(s,0)
      =[ρ^(s−1)+ρ^(M−s−1)]/[(1+y)²(1+ρ^M)].
No spatial, spin, sign, or negative-time alias is omitted. At natural width y=2b/(b+1)>1, ρ<0 and even M makes the coarse coefficient alternate in sign. On the true center δ=0 it is negative at M/3 (M multiple 6), although original C_N at the same positive t equals +1. At fixed root phases δ away from the center, the additional source-transport factor has independent sign. For b≡3 mod 4, the actual temporal offsets δ=±(b+1)/4 are integral and in the block; the source-restored uncut width comparator vanishes exactly there at the same original t, while the original native c2 is genuinely nonzero. This does not assert a vanishing at whichever fixed phase another definition chooses; on this static field the literal native probe may be placed at any phase, and the statement is expressly a phase-dependent fixture. It does not claim positive or negative integrated reader or score.

Exact replay: 2,898 modular checks passed across b={3,9,27}, M={6,12,18}; among them 132 exact special-phase zeros. The companion exact modular verifier preserves the calculation.
