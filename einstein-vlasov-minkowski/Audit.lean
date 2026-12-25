import EinsteinVlasov.Main
open Lean Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  let mods := env.header.moduleNames
  let mut n : Nat := 0
  let mut bad : Array Name := #[]
  let mut axs : Array Name := #[]
  for (c, info) in env.constants.toList do
    if let some i := env.getModuleIdxFor? c then
      if (`EinsteinVlasov).isPrefixOf mods[i.toNat]! then
        n := n + 1
        if info.isAxiom || info.isUnsafe then bad := bad.push c
        let a ← collectAxioms c
        for x in a do
          unless axs.contains x do axs := axs.push x
          unless #[``propext, ``Classical.choice, ``Quot.sound].contains x do bad := bad.push c
  logInfo m!"{toString n} declarations; axioms used: {axs}; bad: {bad}"
