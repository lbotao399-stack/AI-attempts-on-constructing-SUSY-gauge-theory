# Erratum: original-to-target charge-matrix sign and cross-frame phase

Packet 128's original combined frame note/checker used the target charge matrix also in the original slots. The literal original source measure_and_chiral.md §1 defines C_old=−spinJ Γ=diag(−ε,+ε), whereas C_target=diag(+ε,−ε). These are opposite. The physical cross-frame is the real T=iR=−γ5γ4, not the imaginary R=iγ5γ4. The latter remains the correct target-to-target same-C microscopic self-reflection.

- Tᵀ C_target T=C_old, det T=1, gamma spatial conjugations unchanged, time/chirality flipped.
- S_old=−S_target, and T̄ S_old T⁻¹=−S_target=−S_targetᵀ: correct physical Majorana star.
- T maps the target upper temporal current to −barJ_old rather than i barJ_old. Old S_+−=−ε, Qold*=+ε barQ, so Q_target=−√2 barQ_old,ph=√2 ε Q_old,ph*. The physical anticommutator 2(H−P_phys σ) and trace 4H do not change.
- Tᵀ C_target P_± T=C_old P_∓, and the same local auxiliary contraction +6 is unchanged. The clover/anchored and doubled-vs-original gauge/fermion source comparisons remain separate.

The corrected original source note and both independent exact matrix checkers in this directory passed root replay. SHA256 full checker bf0eb0b5b3fa4b6701cc3fd0bf2a74a63f2da3e18e4677744ce19449416f754e; independent opposite-C checker 83ad965da47fd06e3542080ff3fcc5a76a416adaeed416cfbda6870d3aa6dc0b. Earlier exact Packet 128 bytes are preserved; only the cross-frame phase/candidate input convention is corrected, not the independent raw mass-ratio theorem or directional results. No altered regulator or score claim.
