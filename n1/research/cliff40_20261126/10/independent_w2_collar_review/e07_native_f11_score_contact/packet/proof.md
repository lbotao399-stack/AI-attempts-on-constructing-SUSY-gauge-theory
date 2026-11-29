# Native E07 N6 differential F11 score + contact

Pins: bc6284455ea83de261d00b11fd80732315720216, e07_native_vacuum_link_update/README.md and packet/verify.py for actual two-endpoint doubled K; coherent-source F11 relation from e07_AP_G1_three_body_trial_gram/README.md SHA256 eec01ee9c0187add1751e7a10eeafec9500ea9477a22f4686fc0ed9fbbcfec4e. Prior local proof PROOF.md SHA256 ac7b41dc136638fcccb4f4d39b4325a430a4f99628b2ce597631fdca9b8a7c1c computes selected top-half inverse without full refactorization.

Freeze the genuine remaining spatial links. Use original doubled K(q), F=F00=+√det K(q), G=K(q)^−1, a=1/4. For selected fixed top-half ports u,v and S=v u†, use the formal source Q(q,t)=√det(K(q)+tS) on the branch agreeing with F at t=0 (in general analytic complex, not positive for t≠0). Then F11_uv=2a ∂tQ|0=aF u†Gv, exactly. This derivative is a book-keeping source, not a claim about a new physical Fock transfer at t≠0. For a native tangent link derivative D with H=DK, define τ=½tr(GH), m=u†Gv and c=u†GHGv. Then D F11_uv=aF(τm−c). Here c is the actual inverse/Schur contact and cannot be dropped when one differentiates only the determinant weight. If either port moves, add aF[(Du)†Gv+u†G(Dv)], with the literal derivative of that port.

More generally for two link or formal source derivatives with H_i=∂i K, H_12=∂12 K, derivatives of the same square-root branch give
```
(∂12 F)/F = ¼ tr(GH1)tr(GH2) − ½ tr(GH1 GH2) + ½ tr(GH12).
```
If both variations are independent affine top sources H12=0, the middle cross term remains. This is not an F22 formula: a product of formal sources generates a square-root Hessian with the displayed exchange coefficient. A moving source veers through the real mixed H12 term as well. At fixed exterior every native link H and H12 lies in the same endpoint inclusion E, so the traces and inverse sandwich contract the existing 24-coordinate block and selected port Green rows/columns.

For full spatial V multiply by v_W(q)=v_0 exp(s·q), with s the actual four-staple tilt and v_0 the frozen other factors. Thus D(v_W F11_uv)=a v_W F [ (D(s·q)+τ)m − c ] for fixed ports. No scalar Pf division or thermal rescaling is made. For any smooth scalar component f(q)=v_W F11_uv or finite Fock-valued component, normalized S³ Haar has exact integration by parts
```
∫ q_i f = (1/3)∫ ∇_S q_i · ∇_S f,
∫ (q_i q_j − δij/4) f = (1/8)∫ ∇_S (q_i q_j − δij/4) · ∇_S f.
```
This uses −Δ_S eigenvalues 3 and 8; no boundary term. It gives an alternative one-link harmonic receiver from the same Green block, but neither pointwise score nor contact is sign-definite. For q and r independent copies at shared frozen exterior, there is no mixed derivative of either link matrix itself between copies; mixed derivatives of the ordered product act on the separate factors. A shared exterior is not independent thermal information, and no exterior average is computed here.

Replay: python3 -B -S check.py. Exact rational synthetic algebra and S³ polynomial weak-form checks only. No native numerical claim.
