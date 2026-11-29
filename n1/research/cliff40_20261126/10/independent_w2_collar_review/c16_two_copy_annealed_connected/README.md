# Two-copy normalization with shared annealed exterior

Scope: exact bridge for the native outer link F11 under the earlier G1 two-copy construction, not an assertion about which C16 receiver is satisfied or any measured native value. Original doubled K and positive vacuum entry are pinned at bc6284455ea83de261d00b11fd80732315720216 (e07_native_vacuum_link_update/README.md). The actual F11 source derivative and its inverse contact are indexed in ../e07_native_f11_score_contact/README.md at f7bd592954cefee956511d0058f63bccba37ffb8; underlying proof SHA256 47140789ba1e630939af53690df9e2ba86350a8b501c25a5cb6dcf911bbf5005; they supply the derivatives below, not a replacement normalization. The full common H=RR† factor is from e07_AP_G1_augmented_positive_trace/README.md SHA256 71c7dffa4c8326929006319b903813582b1b62ee883ddf5e23c7b50cbf44326d.

## Ordered overlap and what is held fixed

Let ξ denote the native common exterior (all spatial links other than the active link) with its actual measure dμ, and q,r independent normalized Haar link copies *given ξ*. Use a common Hilbert–Schmidt factor Q for the audited positive compression ρ0=QQ†; it may depend on the exterior but is fixed under both source derivatives. Only substitute a matched positive common Q Q†; an unverified signed operator word is not such a factor. If profiling finite F11 input/output channels, insert the same orthogonal Fock projections in both arms and retain the actual covariant ports and thermal Q; the resulting overlap concerns only those retained channels.

For a literal native link operator A(q,ξ;s) (full Wilson factor times selected F11 when appropriate), define Hilbert–Schmidt vectors
 uξ=∫ A(q,ξ;0)Q dq,
 bξ=∫ ∂s A(q,ξ;0)Q dq,
 cξ=∫ ∂t Ã(q,ξ;0)Q dq,
with both sides agreeing at 0. This includes several possible retained channels or nonnegative harmonic weights via direct sums of the corresponding integrated vectors; it does not license signed linear combinations before the norm. Treat Q as frozen: if perturbation changes the physical thermal transfers, their derivatives are additional inputs. The same exterior enters both sides of Z(s,t)=∫⟨ũξ(t),uξ(s)⟩ dμ, where inner product is conjugate-linear in its first argument. This Z is the two-copy overlap mass, not the physical G1 normalizer Tr(HK); ratios using the latter require its own matched derivatives. The two-copy integrand before q,r integration need not be pointwise positive even though Z(0,0)≥0. Assume Z(0,0)>0, common baseline and derivative domination or a legitimate finite cut as needed. A logarithm branch can be taken locally at the positive real Z; cross responses may be complex.

## Exact identity

Write Aξ=||uξ||², Z=∫ Aξ, ν(dξ)=Aξ dμ/Z; on Aξ>0 put α_b=⟨uξ,bξ⟩/Aξ and b⊥=bξ−α_b uξ (similarly c). At baseline the mixed normalized connected derivative is
```
∂s∂t log Z = E_ν[⟨c⊥,b⊥⟩/Aξ]
             + E_ν[α_b overline(α_c)] − E_ν[α_b] E_ν[overline(α_c)]
             + (1/Z) ∫_{Aξ=0}⟨cξ,bξ⟩ dμ.
```
Proof: ∂s Z=∫⟨u,b⟩ and ∂t Z=∫⟨c,u⟩, while ∂s∂t Z=∫⟨c,b⟩. Expand b,c into parallel and perpendicular components and use ∂st log Z = Z_st/Z−Z_s Z_t/Z². First derivatives vanish on Aξ=0, but mixed derivative need not. This procedure normalizes only after integrating the common ξ. Replacing ν by exterior Haar, or averaging pointwise logarithms, loses actual mass weights and the covariance. Fixed ξ and independent q,r do not imply vanishing exterior covariance.

If c=b, all three terms are nonnegative (the covariance is a variance); equivalently the global Gram projected off u is positive. For distinct b,c, real covariance can have either sign; it is bounded in absolute value by sqrt[Varν(α_b) Varν(α_c)]. A sufficient nonnegative real sign is a verified conditional-perpendicular real lower at least this quantity plus the absolute adverse zero-support contribution. A constant α on one side suffices to remove covariance exactly, but is not implied by gauge covariance, independent link draws, or constant determinant sign. Signed or unmatched ρ, and physical sources changing thermal state, require a separate proof; no covariance positivity transfer is claimed for them.

Replay python3 -B -S packet/verify.py. Rational controls include a genuine nonuniform mass weighting (Aξ values 1,4) with every conditional covariance zero but annealed mixed connected response −16/25; same-source gives +16/25. Other cases check a nonzero perpendicular contribution and the exact discarded-zero-support correction. No native exterior assay.
