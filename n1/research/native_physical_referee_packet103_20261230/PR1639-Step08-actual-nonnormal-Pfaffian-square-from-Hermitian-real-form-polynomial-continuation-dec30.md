# Actual nonnormal augmented Pfaffian square from existing native normal theorem

Author exact `Paper.Pfaffian.pfaffian_sq` assumes normal D and Dᵀ C=C D, so it cannot be applied directly to K_f=overlap+Q*Q. General skew Pfaffian square is a standard mathematical theorem; this note supplies a short proof specifically from the author's existing native theorem, avoiding the general nonnormal matrix square-root CRT construction.

Let fixed C be the actual charge conjugation matrix, real, skew, C²=−I. Let D satisfy Dᵀ C=C D. Complex conjugating the relation gives D* C=C bar D. Multiplying by C and using C²=−I yields bar D C=C D*, i.e. (D*)ᵀ C=C D*. Therefore the complex-linear selfdual space is closed under adjoint.

Define H=(D+D*)/2 and G=(D−D*)/(2i). Both are Hermitian and selfdual, and D=H+iG. For every real t, H+tG is Hermitian (normal) and selfdual. Apply exactly the author's theorem:

    Pf_e(C(H+tG))² = det(H+tG) Pf_e(C)².

Let F(z)=Pf_e(C(H+zG))²−det(H+zG) Pf_e(C)². Both Pf_e (even its author's unnormalized finite signed sum) and determinant are polynomial in entries, so F∈ℂ[z] by elementary finite sums and products. F vanishes at every real t, an infinite subset; hence F≡0 in ℂ[z]. Evaluate at z=i and use D=H+iG, giving

    Pf_e(CD)² = det D Pf_e(C)²

for actual C and arbitrary selfdual, not necessarily normal D. In particular this applies to accretive augmented K_f and its K_t=(1−t)I+tK_f: no normality or diagonalization assumed.

After the accepted actual linear locality theorem provides continuous L(K_t) with exp L=det K_t and L(I)=0, the continuous Pf ratio R(t)=Pf_e(C K_t)/(Pf_e(C) exp(L(K_t)/2)) has R²=1 and R(0)=1, so R=1. This proves exact normalized augmented Pf branch independent of admissible gauge connectedness. Formal polynomial identity and native actual skew C0 K check remain to be compiled; the mathematical proof can be written in the article immediately. No statement about nonlinear blocked Majorana integration or positivity of a differently normalized physical Pf.
