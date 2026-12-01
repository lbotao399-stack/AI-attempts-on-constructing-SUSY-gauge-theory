# Native October Calendar: no ratio-three stage can satisfy Fits.logCost

Read-only source pin: [History.lean Stage fields](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/RG/History.lean#L45-L62), [Calendar and Fits](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/RG/History.lean#L64-L118), Git blob `33365810cb4e12dac569e2e3b8d5436268614c0f`; [PathActions.lean Clip](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/RG/PathActions.lean#L139-L146), blob `da99ef6eb9a0467e319ea476f6893d64c7b140de`; [Scale.lean schedule](https://github.com/yang-mills-group/YM/blob/b379615f559643d30b49fb2e05e1efb83d755fc8/submissions/openai-20261028/submission/YM/Lattice/Scale.lean#L26-L36), blob `4efad799c5afc57f59cda001d6708a6f88de80df`.

Fix a stage m, denote (j=J(m+1)) its **incoming** index, (L=(\mathrm{schedule.block}\ m).\mathrm{val}), (p=\mathrm{params}(m+1)), and set
$$
 W=1+p.\mathrm{paths}+p.\mathrm{width}^{-1}+p.\mathrm{columns}
          +p.\mathrm{clip.relaxation}+p.\mathrm{supportExponent}.
$$
There is no invented numeric stage here. `Stage.paths_pos`, `width_pos`, `price_pos` give strictly positive contributions, `columns_ge` gives `columns≥1`, and `Clip.radius_pos` gives `relaxation>0` (also follows from `slow_selector` and positive width). Hence (W>2). The strictness matters; there is no need to assume `Relaxation` or `width` an integer or bounded by one. Those shown fields do not themselves give a sharper uniform W floor.

`Calendar.adm` gives (j\ge4), while `schedule.block_large` gives (L\ge3) and (log L>0). The literal `Fits.logCost` in History.lean lines 115–118 requires
$$
 \frac{\log W}{\log L}\le (j^2)^{-1}.
$$
Multiplication by the positive quantities and exponentiation yield
$$
 L\ge W^{j^2}>2^{j^2}\ge 2^{16}=65536 .
$$
Since the side is a natural odd integer by `block_odd` and the actual Patch constructor at `op`, (L\ge65537); larger actual W or j raises this floor. In particular **L=3 violates this source gate at every period**, even a period satisfying both independent `sizeT` and `fitsPatch` bounds. For orientation, the earlier 2208→736 minimum discussed for the size-only constraint is therefore not an admissible ratio-three candidate at all. At the minimal necessary L and j=4, `fitsPatch` alone also implies (n_c\ge704) if the coarse period is a multiple of four: (L n_c\ge100((j+3)L+1)), so (n_c>700).

This is an exact obstruction to using the literal L=3 #167/#173 finite block **as a full October Fits step**. It does not invalidate that analytic finite transfer, the W6 abstract strongly monotone residual theorem on arbitrary parameter sets, or an alternative revised calendar. A larger L operator could be studied or implemented with subroutines, but equivalence of a chain of small analytic blocks to the original native large-L `op`, including its kernel, contacts and source map, is a separate claim not proved by this inequality. No numerical physical stage or new acceptance is asserted.
