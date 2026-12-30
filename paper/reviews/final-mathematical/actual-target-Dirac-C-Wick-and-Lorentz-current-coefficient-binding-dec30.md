# Literal Target Dirac/Wick signs and Weyl charge covariance

Use exact author bf41 Target.lean lines 80–105, 210–239, Step02.gamma and Symmetry.chargeConj. This is a finite representation check in the physical continuum binding, not a new source or independent current. Let d_μ=1 for μ<3 and d_3=−i (the target timeFactor per tensor time index). Then its Dirac matrices obey exactly
    Γ_M^μ = i d_μ γ_E^μ,
with temporal γ_3 unchanged. Its strength convention is F_E,ρσλ=d_ρ d_σ F_M,ρσλ. Therefore
    Σ Γ_M^ρΓ_M^σ (F_Mλ)_{ρσ}=−Σ γ_E^ργ_E^σ (F_Eλ)_{ρσ}.
This identifies the actual Euclidean local scalar action with the target Minkowski gamma trace contraction and one fixed nonzero factor −1 (plus the fixed physical spinor/current phase already matched), absorbed into the single actual w≠0. No independent phase choice for B+ and B− is needed after choosing their actual conjugate basis. The current contractions transform similarly:
    S_M^μ=−i d_μ S_E^μ,   S'_M^μ=−i d_μ S'_E^μ
for the two gamma orders. Thus ∂_M,μ S_M^μ=0 follows from ∂_E,μ S_E^μ=0 with t_E=i t_M. The overall common physical Q normalization √(2/a) and fixed Wick phase can be absorbed into both z,y; neither the mixing nor the relative anomalous coefficient is altered by this continuation.

For explicit Lorentz intertwiner set σ^μ=(σ_1,σ_2,σ_3,I), ̅σ^μ=g_μμ σ^μ, g=(−1,−1,−1,+1). The exact author Γ_M^μ has off-diagonal blocks σ^μ and ̅σ^μ, verified from Step02.gamma as above. For A∈SL(2,C), S(A)=diag(A,(A†)^−1). Write c_{νμ}=Tr(σ^ν A σ^μ A†)/2∈R. Its definition gives Λ_{νμ}=g_ν g_μ c_{νμ}, and determinant of Hermitian x̂ gives Λ^T gΛ=g. The 2×2 adjugate identity intertwines the lower block:
    adj(A σ^μ A†)=(A†)^−1 adj(σ^μ) A^−1,
since det A=1 and adj(σ^μ)=g_μμ σ^μ. Thus direct block matrix multiplication proves
    S(A) Γ_M^μ S(A)^−1 = Σν c_{νμ} Γ_M^ν
                               =Σν (Λ^−1)_{μν} Γ_M^ν.
Equivalently S(A)^−1 Γ_M^{ρ'} S(A)=Σρ Λ_{ρ'ρ} Γ_M^ρ. Contracting the exact target strength covariance
    U(A)(Fρσλ)_α(x)U(A)^−1
       =Σρ'σ'β Λ_{ρ'ρ}Λ_{σ'σ}(S(A)^−1)_{αβ}(Fρ'σ'λ)_β(Λx)
with either gamma current order gives
    U(A)J^μ_α(x)U(A)^−1
       =Σνβ (Λ^−1)_{μν}(S(A)^−1)_{αβ} J^ν_β(Λx).
It is the contravariant-vector/inverse-spinor convention of the target operator transformation, not an arbitrary sign from Euclidean reflection. Integrate the transformed vector with the correspondingly transformed charge one-form. The exact compact boost normal deformation (U10 13:58:36 §6, D01 STRICT ACCEPT) makes the stable local commutator independent of this spacelike normal using actual real-time conservation and locality. Its upper two components thus transform by A^−1 exactly as the target covariant law. The common sector vacuum is Lorentz invariant (actual B7 fibre proof14:09:50), and Q kills it; the derivation covariance on the polynomial vacuum domain gives the stated Q matrix law. Translation covariance similarly follows by moving the compact smearing by finite amounts, or the actual closed translation generator relation. For Schwartz tests use the actual fixed-time and graph extension14:12:44.

This verifies the literal gamma, vector and Weyl sign conventions for the already constructed physical current and exact local bilinear rule; it assumes actual Wightman covariance and the fixed physical phase C_t=−C_o, λ_t=iλ_o. It does not assert a numerical value for w,z,y, nor introduce a new anomalous term. 

Mixed algebra sign audit: the actual closed Euclidean charge proof gives a linear translation anticommutator with positive time coefficient aI. Once the above literal Weyl covariance is bound, its linear map from the actual lower translation generators P_μ=−i d/ds U(s e_μ)|0 to Hermitian two-spinor matrices is uniquely a Σσ^μ P_μ. Indeed U(A)P_μU(A)^−1=ΣνΛ_{νμ}P_ν and the same block identity gives ΣμΛ_{νμ}σ^μ=A^−1σ^ν(A†)^−1. Spatial rotations force one common spatial coefficient and a scalar time coefficient; a single nontrivial boost forces equality of these coefficients. The actual time coefficient is already positive; scaling both reflected charges by √(2/a) yields exactly 2σ^μ P_μ with the target's lower-generator convention, irrespective of the alternative notation for a contravariant spatial momentum. The equal-chirality bracket remains zero. The sesquilinear form in Target is the ordinary expansion using Q,Qstar adjoint restrictions (no strong charge-limit assertion).
