# Strict sign region for the exact real-mass finite-heat Pfaffian

This is a finite same-gauge-field result on the literal regular support, with an explicit index-four hypothesis for the orientation sign. It does not assert pointwise positivity for the prescribed interacting fitted mass, and does not use a physical mass gap.

Use the literal Paper.Step02 regulator margin H²>=1/2 and ||H||<=13 on the original regular support. The literal constant real pairing J satisfies H^T J=JH, J^2=−I, and C=ΓJ with Γ^2=1 and ΓJ=JΓ. These are the actual strict fixed-pair conventions, not the different old raw lambda phase. At Fock temperature T>0 and real additive mass m the skew matrix is

 A_T(m)=C(D_T−mI)=(1/2) J [ α Γ + tanh(TH) ],    α=1−2m.

Both Γ and H are Hermitian and invariant under the same quaternionic antiunitary J conjugation. The bracket is Hermitian with that antiunitary, so its eigenvalues have even multiplicity. It is invertible whenever

 |α| < s_T := tanh(T/√2).

Indeed the singular values of tanh(TH) are >=s_T by the actual Wilson regulator band, while ||α Γ||=|α|. More explicitly for every vector v,

 ||A_T(m) v|| >= (s_T−|α|)||v||/2,

because J is unitary. This is an estimate of the auxiliary skew matrix, not the physical overlap gap. The path α→0 stays in this region.

Let d=12N⁴, r_- the negative rank of H, I=(d−2r_-)/2 = Tr(sign H)/2. A quaternionic orthonormal eigenframe diagonalizes H into paired real eigenvalues while preserving the fixed symplectic J under transpose. On one negative pair tanh(T H) contributes one negative scalar to the paired Pfaffian; on one positive pair it contributes a positive scalar. Relative to Pf(J), the sign at α=0 is (-1)^(r_-/2). Relative to the literal normalizing Pf(C)=Pf(JΓ), the additional sign is (-1)^(d/4), since Γ's negative rank is d/2. Thus the sign of Pf(A_T(m))/Pf(C) throughout the region is

 (-1)^((r_-−d/2)/2) = (-1)^(-I/2).

Reality can equally be checked by symplectic conjugation; the continuous normalized Pf cannot change sign along an invertible real path. If the **actual field** has I in 4Z, this sign is +1. For all fields in that index-four regime, the modulus bound gives

 Pf(A_T(m))/Pf(C) >= [(s_T−|α|)/2]^(d/2)>0,

because |Pf(C)|=1 in the original canonical paired basis. The sign proof is independent of even N (the physical all-AP N is even in the target); the factors d/4 cancel in the ratio. It does not infer positivity for a field merely from index parity.

For the exact tuned free mass m_T=(1−tanh T)/2, the displayed region is not guaranteed by the regulator margin alone, since tanh T>s_T. However choose the original allowed constants in their order with r0 enlarged if necessary so r1>max(r0,e^-√2), r1<sigma²<1. On the same proposed physical interval m_T±r1^T, its positive endpoint m_+=m_T+r1^T has

 α_+=tanh T−2r1^T ∈ (−s_T,s_T)

eventually in the actual T=radiusB schedule. Indeed tanh T−s_T <=1−s_T<=2e^-√2T and r1^T>e^-√2T; α_+ remains positive for large T. This endpoint is inside the proposed interval's upper edge and is a genuine real onsite mass, with the complete heat energy, gauge cutoff, centered scalar, and literal Haar law unmodified. On a physical cutoff whose whole nonzero support is verified index-four, the full finite partition is then strictly positive at the same endpoint, with the literal pointwise determinant lower bound above and a nonzero gauge support integral; without that global index-four supplier only the fieldwise result applies. The earlier direct finite heat reflection cone and finite polynomial argument gives nonnegativity separately on the full real interval and must be kept.

This observation does not show the selected zero relevant mass lies in the positive spectral region. The actual interacting fitted value may be below its threshold, so even index4 of H alone does not settle its sign. Nor can one use m_+ instead of the true fitted mass in the continuum: an exponentially small in T mass error may be much larger than the physical vanishing spacing. The complete selected normalized denominator at the actual fit remains a separate source requirement.
