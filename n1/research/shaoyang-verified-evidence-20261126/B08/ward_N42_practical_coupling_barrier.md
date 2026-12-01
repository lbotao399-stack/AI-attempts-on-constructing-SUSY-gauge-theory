# N42 original compact Ward: obstruction in the present coupling certificate

The existing enclosure proves a root on a positive-width interval at extremely small fixed-bare g, **not** at moderate g. Even replacing the coarse complement coefficient by its literal sharp-power tree formula and retaining exactly the half-inverse-coupling tilt does not recover a practical window. The following tracks the constants, not a physical obstruction.

Write V=42^4, M=3V−3, D=9V−3, n=6V. Keep the original Wilson normalization exp(−S_W/g²), Majorana vacuum and both signed clover sources. In the matched unlogged unit K_N P_0 g^D, the exact expression used as an upper-bound coefficient in the pure tree exterior proof is

    Ctree = A^M η^(−6) (1/16 + 216·2^(3M/2)) L_W^(D/2),
    A = 1/(2√π), η = 1/5644800000000000, L_W = 24112529847.

This is the displayed coefficient of ward_global_tree_haar_upper.md, not the padded C_co from the later vacuum ledger. With π<4, A>1/4, the bracket >2^M, η<1 and L_W>10^10, so Ctree>2^(−M)10^(5D)>10^(5D−M). The exact determinant product of ward_vacuum_measure_matching.md gives K_N<10^(20V): use s(k)>4/441>10^(−3), 2π<10, √V and existing finite prefactors (indeed even K_N<10^(14V) follows). No determinant decimal or fitted interval is needed.

The full exterior signed-source proof first applies the pointwise absolute cofactor bound 9^(n−1) and the free Pfaffian floor 21^(−n). Then S_W exp(−S_W/g²) ≤ (2/e)g² exp(−S_W/(2g²)) pays the g^(−2) of the physical insertion. Even with the exact Ctree and the tighter tilt 2^(D/2), the coefficient in this proof's source-error majorant is

    Cext = [12·(2/e)/9] · 2^(D/2) · N^8 · 189^n · Ctree/K_N
         > 10^(5D−M+2n−20V) = 10^105797652.

Here the 12 bounds 2√(p_s p_o), p_s,p_o ≤6, and N^8 bounds N^3 times the maximum source scaling N^5, covering all six channels. The prefactor [12·(2/e)/9]·2^(D/2)·N^8 exceeds 1 (e<3, D>2). Likewise the vacuum exterior majorant without tilt already exceeds the same power. This bound is on the value of a **chosen majorant**, not from below on any physical exterior integral.

Let L=log(1/g). The current sign proof budgets 1/40 for each raw matched numerator error; even allowing the entire budget to the exterior requires **L > 10^105797652** within this proof. At g=e^(−100), L=100 already, so this method excludes even that exceptionally weak bare coupling from certification. The coarser existing g0 and derivative g1 are not needed for the conclusion. Moreover the central analysis alone currently assumes g≤(10^(−11)/4)², but fixing only this restriction would not change the displayed barrier. No certified positive-width moderate window has been identified.

The exponential-in-volume losses are separately visible: L_W^(D/2) maps long individually estimated gauge words to the common total plaquette energy; (9·21)^n estimates the entire signed cofactor against a free floor by unrelated extrema; η^(−6) comes from charged holonomy localization, and 2^(D/2) from throwing away half the action to pay the insertion. Reducing polynomial prefactors, replacing padded tree exponents, or improving leading-root decimals cannot repair those two extensive factors. The regular-flat tube shows one cannot uniformly obtain an exponentially small exterior just by assigning an action gap outside the central charts; its positive g^D pure-Haar contribution exists on the exact zero-action manifold. Possible useful replacement evidence would be a **relative**, signed two-clover exterior estimate under the same compact Haar/Wilson law and same K_N P_0 normalization, jointly exploiting the local free spectrum and paired source, or independently certified actual compact endpoint signs at a specified finite coupling with uniform continuity bounds. None is supplied here; no fixed-output or volume-uniform inference.
