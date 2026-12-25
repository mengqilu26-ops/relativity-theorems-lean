# Hawking radiation in Lean 4

Source: `hawking-radiation-gravitational-collapse.md` in atlas-lean pull request 41569.
Compiled with Lean 4.35.0 and the matching Mathlib. (atlas-lean itself pins 4.36.0; not tried there.)

## Main theorem (`Hawking/Main.lean`, `hawking_radiation`): proved from the hypotheses under "Assumed"

For each angular mode (ℓ,m) of the massless scalar field outside a star collapsing to a Schwarzschild
black hole of mass M: the expected number of quanta in a normalised outgoing wave packet has a limit
as its retarded time u₀ → ∞, and in the limit of narrow frequency bands around ω₀ that limit is
Γ_ℓ(ω₀) / (e^{2πω₀/κ} − 1), with κ the surface gravity (proved equal to 1/4M).

`#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`, so there is no `sorry` and no added axiom
(`AxiomCheck.lean`).

Also proved: the barrier's transmission probability Γ lies in (0,1] with Γ + |R|² = 1 and is determined
by the radial equation; the late packet splits into a transmitted and a reflected part; the Planck
factor follows from the logarithmic short-distance form; separation of variables; the Kruskal
coordinate identity; exponential ray tracing; for a C³ ray-tracing map with P' > 0,
−(1/4π) log|P(U) − P(U')| equals −(1/4π) log|U − U'| plus a C² function (an identity between kernels;
no state is constructed).

## Assumed (hypotheses of the theorem, not axioms)

1. `HadamardAtHorizon`: half the symmetrised two-point function of the mode on an ingoing null line outside
   the star is −(1/4π) log|U − U'| plus a C² function, up to the horizon.
2. `NoIncomingRadiation`: the state has no quanta in late incoming modes. **The page omits this.**
   `hawking_radiation_incoming` (proved) shows that n(ω) incoming quanta per mode, uncorrelated with the
   horizon modes, add (1 − Γ) n(ω₀) to the answer. An early-time heat bath is the physical example.
3. The canonical commutation relations and positivity of the state (`ModeFieldState`).

## Missing

- The derivation of assumption 1 from a Hadamard state of the four-dimensional field.
- The four-dimensional quantum field itself: the theorem is stated one (ℓ,m) mode at a time.
- The collapsing star. The theorem concerns the Schwarzschild region `v > vs` outside it, and the collapse enters only
  through assumption 1. The ray-tracing results in `Collapse.lean` take a map v = P(U) as given and are not used in the main
  theorem.
- A proof that some state satisfies all the hypotheses. None is included, so it is not shown in Lean that the hypotheses are
  consistent.
- An independent review of the Lean statement. None has been completed.

## Building

See the [top-level README](../README.md). From the top folder: `lake build Hawking`.
