# Larson–Penston collapse in Lean 4

**Proved.** `LarsonPenston.larson_penston_collapse` in `LP/Main.lean`: the isothermal theorem of Guo, Hadžić and Jang (2021),
with every clause of the page's isothermal statement. There are no hypotheses, no `sorry` and no added axioms
(`#print axioms` gives only `propext`, `Classical.choice`, `Quot.sound`). The physical definitions are in `LP/Statement.lean`.
Beyond the page, it also shows that the sonic point lies in (2,3) and is crossed on the Larson–Penston branch.

**Checked.** Built from scratch with Lean 4.35.0 and Mathlib 4.35.0; Lean's `leanchecker` replayed all 16 files through the kernel.
`Audit.lean` restates the theorem and prints the axioms. `Sanity.lean` tests the divergence, gradient and Laplacian conventions.

**Not covered.**
- No independent review of the Lean statement against the page has been completed.
- The page's closing sentence on polytropic gases (1 < γ < 4/3, Guo–Hadžić–Jang–Schrecker 2022) is a separate theorem. It is not formalized.

**Build.** See the [top-level README](../README.md). From the top folder: `lake build LP`.

`BLUEPRINT.md` is the proof plan written before the proofs; some Lean proofs took a slightly different route.
