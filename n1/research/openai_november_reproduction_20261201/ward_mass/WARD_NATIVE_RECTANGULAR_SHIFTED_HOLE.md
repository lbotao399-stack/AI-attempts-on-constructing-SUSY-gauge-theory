# A common signed AP control for the rectangular midpoint

Use exactly the magnetic reading and two two-step marks of [the native rectangular bond fixture](WARD_NATIVE_RECTANGULAR_BOND_MASK.md), with \(N_s=36\), \(N_t=36\) or \(38\), \(m=-1/2\), and mark centers 2 and 14. Take every link trivial except the original one spatial bond, equal to \(u=(399+40\mathbf n)/401=\cos\epsilon+\mathbf n\sin\epsilon\) at every time other than one missing slice \(\ell\). At \(\ell\) set that bond to identity. Compare \(\ell=26\) and \(\ell=27\) **within** each rectangle.

The electric clover at the marked strips still vanishes; the magnetic mark is the same pure neutral field as before and the neutral AP precision is literally free. Thus the complete divided BB rows at those marks are unchanged, exactly, even though the charged sea is no longer diagonal in time momentum. In particular both original spin components have certified nonzero intervals by the immutable static checker. In counting the Wilson action, the nontrivial spatial plaquettes contribute \(4(N_t-1)(1-\cos\epsilon)\), and the two nontrivial temporal plaquettes add \(2(1-\cos\epsilon)\). The two configurations are translations and hence have identical Wilson weights and identical oriented **full** Pfaffians, including the different rectangular AP seams. To fix the orientation directly, the flat heavy precision obeys \(\|D_{\mathrm{flat}}^{-1}\|\le2\). This follows from \(|m+W(p)|^2+\sum_\mu\sin^2p_\mu\ge1/4\): putting \(w_\mu=1-\cos p_\mu\), it equals \(1/4+\sum_\mu w_\mu+2\sum_{\mu<\nu}w_\mu w_\nu\). Changing a single bond per time slice costs at most \(2\|\operatorname{Ad}u-I\|\le4\sin\epsilon\) by the two directed spin-projector terms and the disjoint spatial supports within each slice. This bound is uniform along the continuous interpolation from identity to every nontrivial bond value. The Neumann relative norm is at most \(8\sin\epsilon=320/401<1\), so neither charged orientation crosses zero. Temporal translation on AP spinors uses the seam sign; equivalence of the precision under this translation gives equality of Pfaffian magnitudes, and positivity fixes equality of signs.

For the tested plaquette the mask at time \(t\) is \(1_{\{(1-\frac12\operatorname{tr}U_p(t))/2>1/500\}}\), where its inner variable takes values \(1/401\) off the hole and zero on the hole. The exact table of mask decisions is therefore

| Missing slice | Mask at 26 | Mask at 27 |
|---|---:|---:|
| 26 | 0 | 1 |
| 27 | 1 | 0 |

With \(N_t=36\) the long bare arc midpoint is 26; with \(N_t=38\) it is 27. Using time 26 in the padded reader exchanges the two nonzero masked reads on this pair; the complementary read exchanges in the opposite direction. Within one rectangle the two configurations even have the same original unmarked signed read. This is an acceptance test for the slice address, with the actual operator and true signed sea retained. A symmetric two-atom average of this pair would cancel the mistake. Neither that average nor the fixed-field certificate measures the ambient Haar masked return or \(Z_{38}/Z_{36}\).

## Full charged-sea replay

The static selected update on the two bond endpoints is a time-circulant matrix \(A\) in the native AP mesh. Choose the determinant-lemma ordering so that removing one bond update zeros those rows of \(A-I\). Then \(A_{\ell}=A-\Pi_\ell(A-I)\) satisfies \(A_{\ell}A^{-1}=I-\Pi_\ell+\Pi_\ell A^{-1}\); its determinant is the time-diagonal inverse minor. The static charged spin-block denominators are \(D_f=|1+\xi a_f|^2+|\xi|^2 b_f^2\), where \(a_f\) is even, \(b_f\) odd and \(\xi=1-e^{-2i\epsilon}\) up to color choice. The odd off-diagonal elements of the inverse average vanish; its diagonal pair is \(z,\overline z\) where \(z=N_t^{-1}\sum_f(1+\overline\xi a_f)/D_f\). Spin duplication gives positive sea quotient \(|z|^4\) relative to the corresponding static sea. The real repeated interval algorithm certifies:
    
| \(N_t\) | One-hole sea relative to its own flat Pfaffian |
|---|---:|
| 36 | \([933761560656850362133383878027721232783474414280,933761560656850362133383878027721232783474416051]10^{-48}\) |
| 38 | \([930138463193517281280040254809013210175543964263,930138463193517281280040254809013210175543966129]10^{-48}\) |

[Replay](check_ward_native_rectangular_one_hole_mask.mjs) evaluates the interval coefficient sums, the signed channel swap, and a separate floating-point dense time-domain check with the physical deleted rows.
