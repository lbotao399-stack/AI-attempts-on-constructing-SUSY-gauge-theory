# `ScalarStep`

If a theory has a frame in the free multiplet and no nonzero left scalar of dimension four and right spin two is closed, each invariant closed field of dimension at
most six is a multiple of `φ` plus a variation. The other premises are the rules for labels in the leaf.
Proved: `Recon.scalarStep` (`Recon/Proof/ScalarStep.lean`).

The 16 further statements are in `Recon/Stmt/{FreeStep,FreeScalar}.lean`, composed in `Recon/Compose/{FreeStep,FreeScalar}.lean`. In the free multiplet: tables of the closed scalars
(`Special`, `Indep`, `RedTab`, `Live`, `Twelve`, `Count`), and the bracket that maps `K` to a nonzero multiple of `S²` (`ContractK`, `FlowK`). In the
theory: averages over the rotations (`Mean`, `MeanLim`, `Primitive`), and the weights of limits of subspaces (`VarWt`, `Lowest`, `WeightLim`).
